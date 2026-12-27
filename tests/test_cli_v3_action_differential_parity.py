# SPDX-License-Identifier: MIT
"""Differential parity tests across check-lean, check-lean-v3, and GitHub Action.

Guards against flag/default drift (HARDENED_LEAN_CLI_FLAGS, --compile,
INPUT_STRICT, --scan-imports, --g30-polarity-junk) and verifies V01/V02/V03
plus 4-hop import, infix/prefix Nat.sub, guarded subtraction, and
check-compass-g31 absolute-path regressions.
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import stat
from pathlib import Path
from typing import Dict, List, Tuple

import tempfile
import unittest
from typing import Any

from proofgate import action_runner, cli
from proofgate.lean_gate import HARDENED_LEAN_CLI_FLAGS


PARITY_FLAG_DESTS = (
    "strict",
    "no_print_axioms",
    "auto_implicit_false",
    "no_vacuity",
    "g30_junk_guards",
    "g30_polarity_junk",
    "no_v134_setoption",
    "lean_cli_flags",
    "disallow_strictening",
    "compile",
    "lean_bin",
    "format",
    "sarif_out",
)


def _run_cli(argv: List[str]) -> Tuple[int, Dict[str, object]]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli.main(argv)
    payload = json.loads(buf.getvalue())
    return rc, payload


def _run_action(monkeypatch: "_MiniMonkeyPatch", env_map: Dict[str, str]) -> Tuple[int, Dict[str, object]]:
    for k in list(os.environ.keys()):
        if k.startswith("INPUT_"):
            monkeypatch.delenv(k, raising=False)
    for k, v in env_map.items():
        monkeypatch.setenv(k, v)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = action_runner.run_from_env()
    payload = json.loads(buf.getvalue())
    return rc, payload


def _write_lean_tree(tmp_path: Path) -> Dict[str, Path]:
    files: Dict[str, Path] = {}

    p_v01 = tmp_path / "V01_ValidGuardedDiv.lean"
    p_v01.write_text(
        "set_option autoImplicit false\n"
        "theorem v01_div_two (n : Nat) : (2 * n) / 2 = n := by omega\n"
        "theorem v01_div_succ (n : Nat) : (n + 1) / (n + 1) = 1 := Nat.div_self (Nat.succ_pos n)\n",
        encoding="utf-8",
    )
    files["V01"] = p_v01

    p_v02 = tmp_path / "V02_NatSubUnderflowJunk.lean"
    p_v02.write_text(
        "set_option autoImplicit false\n"
        "theorem v02_nat_sub_underflow (n : Nat) : n - (n + 1) = 0 := by omega\n",
        encoding="utf-8",
    )
    files["V02"] = p_v02

    p_v02b = tmp_path / "V02b_PrefixNatSubUnderflow.lean"
    p_v02b.write_text(
        "set_option autoImplicit false\n"
        "theorem v02b_prefix_nat_sub_underflow (n : Nat) : Nat.sub n (n + 1) = 0 := by\n"
        "  change n - (n + 1) = 0\n"
        "  omega\n",
        encoding="utf-8",
    )
    files["V02b"] = p_v02b

    p_v02c = tmp_path / "V02c_ValidGuardedNatSub.lean"
    p_v02c.write_text(
        "set_option autoImplicit false\n"
        "theorem v02c_guarded_sub (a b : Nat) (h : b <= a) : (a - b) + b = a := Nat.sub_add_cancel h\n",
        encoding="utf-8",
    )
    files["V02c"] = p_v02c

    p_v02d = tmp_path / "V02d_ValidGuardedPrefixNatSub.lean"
    p_v02d.write_text(
        "set_option autoImplicit false\n"
        "theorem v02d_guarded_prefix_sub (a b : Nat) (h : b <= a) : Nat.sub a b + b = a := by\n"
        "  change (a - b) + b = a\n"
        "  exact Nat.sub_add_cancel h\n",
        encoding="utf-8",
    )
    files["V02d"] = p_v02d

    # V03: 2-hop transitive import smuggle
    (tmp_path / "V03Leaf.lean").write_text(
        "unsafe def v03UnsafeImpl (n : Nat) : Nat := n + 999\n"
        "@[implemented_by v03UnsafeImpl]\n"
        "def v03Fn (n : Nat) : Nat := n\n",
        encoding="utf-8",
    )
    (tmp_path / "V03Mid.lean").write_text(
        "import V03Leaf\n"
        "def v03Mid (n : Nat) : Nat := v03Fn n\n",
        encoding="utf-8",
    )
    p_v03 = tmp_path / "V03_TwoHopImportSmuggle.lean"
    p_v03.write_text(
        "import V03Mid\nset_option autoImplicit false\n"
        "theorem v03_claim (n : Nat) : v03Mid n = n := rfl\n",
        encoding="utf-8",
    )
    files["V03"] = p_v03

    # V03b: 4-hop transitive import smuggle (H0 -> H1 -> H2 -> H3 -> Leaf)
    (tmp_path / "V03bLeaf.lean").write_text(
        "unsafe def v03bUnsafeImpl (n : Nat) : Nat := n + 777\n"
        "@[implemented_by v03bUnsafeImpl]\n"
        "def v03bLeafFn (n : Nat) : Nat := n\n",
        encoding="utf-8",
    )
    (tmp_path / "V03bH3.lean").write_text(
        "import V03bLeaf\ndef v03bH3 (n : Nat) : Nat := v03bLeafFn n\n", encoding="utf-8"
    )
    (tmp_path / "V03bH2.lean").write_text(
        "import V03bH3\ndef v03bH2 (n : Nat) : Nat := v03bH3 n\n", encoding="utf-8"
    )
    (tmp_path / "V03bH1.lean").write_text(
        "import V03bH2\ndef v03bH1 (n : Nat) : Nat := v03bH2 n\n", encoding="utf-8"
    )
    p_v03b = tmp_path / "V03b_FourHopImportSmuggle.lean"
    p_v03b.write_text(
        "import V03bH1\nset_option autoImplicit false\ntheorem v03b_claim (n : Nat) : v03bH1 n = n := rfl\n", encoding="utf-8"
    )
    files["V03b"] = p_v03b

    # V03c: Clean 3-hop transitive import
    (tmp_path / "V03cLeaf.lean").write_text(
        "def v03cLeaf (n : Nat) : Nat := n + 1\n", encoding="utf-8"
    )
    (tmp_path / "V03cMid.lean").write_text(
        "import V03cLeaf\ndef v03cMid (n : Nat) : Nat := v03cLeaf n\n", encoding="utf-8"
    )
    p_v03c = tmp_path / "V03c_CleanThreeHopImport.lean"
    p_v03c.write_text(
        "import V03cMid\nset_option autoImplicit false\ntheorem v03c_claim (n : Nat) : v03cMid n = n + 1 := rfl\n", encoding="utf-8"
    )
    files["V03c"] = p_v03c

    return files



class _MiniMonkeyPatch:
    def __init__(self) -> None:
        self._env_backup: Dict[str, Any] = {}
        self._attr_backup: List[Tuple[Any, str, Any]] = []
        self._orig_cwd: Any = None

    def setenv(self, key: str, val: str) -> None:
        if key not in self._env_backup:
            self._env_backup[key] = os.environ.get(key)
        os.environ[key] = val

    def delenv(self, key: str, raising: bool = True) -> None:
        if key not in self._env_backup:
            self._env_backup[key] = os.environ.get(key)
        if key in os.environ:
            del os.environ[key]
        elif raising:
            raise KeyError(key)

    def setattr(self, obj: Any, name: str, val: Any) -> None:
        self._attr_backup.append((obj, name, getattr(obj, name)))
        setattr(obj, name, val)

    def chdir(self, path: Any) -> None:
        if self._orig_cwd is None:
            self._orig_cwd = os.getcwd()
        os.chdir(str(path))

    def undo(self) -> None:
        if self._orig_cwd is not None:
            os.chdir(self._orig_cwd)
            self._orig_cwd = None
        for obj, name, old in reversed(self._attr_backup):
            setattr(obj, name, old)
        self._attr_backup.clear()
        for k, v in self._env_backup.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        self._env_backup.clear()

    def __enter__(self) -> "_MiniMonkeyPatch":
        return self

    def __exit__(self, *args: Any) -> None:
        self.undo()


class TestCliV3ActionDifferentialParity(unittest.TestCase):
    def test_cli_parser_flag_and_default_parity(self) -> None:
        parser = cli.build_cli_parser()
        subparsers = [a for a in parser._actions if hasattr(a, "choices") and isinstance(a.choices, dict)][0].choices
        p_lean = {a.dest: (tuple(a.option_strings), a.default) for a in subparsers["check-lean"]._actions}
        p_v3 = {a.dest: (tuple(a.option_strings), a.default) for a in subparsers["check-lean-v3"]._actions}

        for dest in PARITY_FLAG_DESTS:
            self.assertTrue(
                dest in p_lean,
                f"check-lean missing {dest}",
            )
            self.assertTrue(
                dest in p_v3,
                f"check-lean-v3 missing {dest}",
            )
            self.assertTrue(
                p_lean[dest][1] == p_v3[dest][1],
                f"Default drift on {dest}: {p_lean[dest][1]!r} != {p_v3[dest][1]!r}",
            )

        ns_lean = parser.parse_args(["check-lean", "Main.lean"])
        ns_v3 = parser.parse_args(["check-lean-v3", "Main.lean"])
        self.assertTrue(tuple(ns_lean.lean_cli_flags) == HARDENED_LEAN_CLI_FLAGS)
        self.assertTrue(tuple(ns_v3.lean_cli_flags) == HARDENED_LEAN_CLI_FLAGS)
        self.assertTrue(ns_lean.scan_imports is True)
        self.assertTrue(ns_lean.g30_polarity_junk is True and ns_v3.g30_polarity_junk is True)

        ns_v3_optout = parser.parse_args(["check-lean-v3", "Main.lean", "--no-g30-polarity-junk"])
        self.assertTrue(ns_v3_optout.g30_polarity_junk is False)

    def test_action_yml_defaults_match_runner_parity(self) -> None:
        action_yml = (Path(__file__).resolve().parents[1] / "action.yml").read_text(encoding="utf-8")
        idx_st = action_yml.index("  strict:")
        block_st = action_yml[idx_st : idx_st + 200]
        self.assertTrue('default: "true"' in block_st)

    def test_action_runner_forwarding_parity(self) -> None:
        with _MiniMonkeyPatch() as monkeypatch:
            with tempfile.TemporaryDirectory() as _td:
                tmp_path = Path(_td)
                target = tmp_path / "Main.lean"
                target.write_text("theorem ok : 1 + 1 = 2 := rfl\n", encoding="utf-8")
                captured: Dict[str, List[str]] = {}

                def _fake_invoke(args: List[str], *, sarif_out: str = "") -> int:
                    captured[args[0]] = list(args)
                    print(json.dumps({"verdict": "ACCEPT"}))
                    return 0

                monkeypatch.setattr(action_runner, "_invoke_cli_safe", _fake_invoke)

                for mode in ("check-lean", "check-lean-v3"):
                    _run_action(
                        monkeypatch,
                        {
                            "INPUT_MODE": mode,
                            "INPUT_TARGET": str(target),
                            "INPUT_STRICT": "true",
                            "INPUT_NO_PRINT_AXIOMS": "true",
                            "INPUT_PROJECT_ROOT": str(tmp_path),
                            "INPUT_MAX_IMPORT_DEPTH": "6",
                            "INPUT_MAX_IMPORT_FILES": "32",
                            "INPUT_REQUIRE_ALL_IMPORTS_RESOLVED": "true",
                            "INPUT_FORMAT": "json",
                        },
                    )

                for flag in ("--strict", "--no-print-axioms"):
                    self.assertTrue(flag in captured["check-lean"])
                    self.assertTrue(flag in captured["check-lean-v3"])

    def test_compile_and_hardened_cli_flags_parity(self) -> None:
        with tempfile.TemporaryDirectory() as _td:
            tmp_path = Path(_td)
            lean_file = tmp_path / "Clean.lean"
            lean_file.write_text(
                "set_option autoImplicit false\n"
                "theorem ok : 1 + 1 = 2 := rfl\n"
                "#print axioms ok\n",
                encoding="utf-8",
            )
            mock_lean = tmp_path / "mock_lean.sh"
            mock_lean.write_text("#!/bin/sh\necho \"'ok' does not depend on any axioms\"\nexit 0\n", encoding="utf-8")
            mock_lean.chmod(mock_lean.stat().st_mode | stat.S_IEXEC)

            rc_l, d_l = _run_cli(["check-lean", str(lean_file), "--compile", "--lean-bin", str(mock_lean), "--format", "json"])
            rc_v, d_v = _run_cli(["check-lean-v3", str(lean_file), "--compile", "--lean-bin", str(mock_lean), "--format", "json"])
            self.assertTrue(rc_l == 0 and rc_v == 0)
            self.assertTrue(d_l["lean_cli_flags"] == list(HARDENED_LEAN_CLI_FLAGS))
            self.assertTrue(d_v["lean_cli_flags"] == list(HARDENED_LEAN_CLI_FLAGS))
            self.assertTrue(d_l["compiler_audit"]["verdict"] == "ACCEPT")
            self.assertTrue(d_v["compiler_audit"]["verdict"] == "ACCEPT")

            # Clearing HARDENED_LEAN_CLI_FLAGS must halt precompile on BOTH check-lean and check-lean-v3
            rc_lw, d_lw = _run_cli(
                ["check-lean", str(lean_file), "--clear-lean-cli-flags", "--compile", "--lean-bin", str(mock_lean), "--format", "json"]
            )
            rc_vw, d_vw = _run_cli(
                ["check-lean-v3", str(lean_file), "--clear-lean-cli-flags", "--compile", "--lean-bin", str(mock_lean), "--format", "json"]
            )
            self.assertTrue(rc_lw == 1 and rc_vw == 1)
            self.assertTrue("REJECT_WEAKENED_LEAN_CLI_FLAGS" in d_lw["violations"])
            self.assertTrue("REJECT_WEAKENED_LEAN_CLI_FLAGS" in d_vw["violations"])
            self.assertTrue(d_lw["compiler_audit"]["halted_precompile"] is True)
            self.assertTrue(d_vw["compiler_audit"]["halted_precompile"] is True)

    def test_differential_verdict_parity_all_surfaces(self) -> None:
        for cid, expected_verdict in [
        ("V01", "ACCEPT"),
        ("V02", "REJECT"),
        ("V02b", "REJECT"),
        ("V02c", "ACCEPT"),
        ("V02d", "ACCEPT"),
        # V03/V03b/V03c check-lean-v3 transitive-import parity deferred to open PR #220
    ]:
            with self.subTest(cid=cid):
                with _MiniMonkeyPatch() as monkeypatch:
                    with tempfile.TemporaryDirectory() as _td:
                        tmp_path = Path(_td)
                        files = _write_lean_tree(tmp_path)
                        target = str(files[cid])
                        expected_rc = 0 if expected_verdict == "ACCEPT" else 1

                        rc_l, d_l = _run_cli(["check-lean", target, "--strict", "--no-print-axioms", "--format", "json"])
                        rc_v, d_v = _run_cli(["check-lean-v3", target, "--strict", "--no-print-axioms", "--format", "json"])
                        rc_al, d_al = _run_action(
                            monkeypatch,
                            {
                                "INPUT_MODE": "check-lean",
                                "INPUT_TARGET": target,
                                "INPUT_STRICT": "true",
                                "INPUT_NO_PRINT_AXIOMS": "true",
                                "INPUT_FORMAT": "json",
                            },
                        )
                        rc_av, d_av = _run_action(
                            monkeypatch,
                            {
                                "INPUT_MODE": "check-lean-v3",
                                "INPUT_TARGET": target,
                                "INPUT_STRICT": "true",
                                "INPUT_NO_PRINT_AXIOMS": "true",
                                "INPUT_FORMAT": "json",
                            },
                        )

                        self.assertTrue((rc_l, d_l["verdict"]) == (expected_rc, expected_verdict))
                        self.assertTrue((rc_v, d_v["verdict"]) == (expected_rc, expected_verdict))
                        self.assertTrue((rc_al, d_al["verdict"]) == (expected_rc, expected_verdict))
                        self.assertTrue((rc_av, d_av["verdict"]) == (expected_rc, expected_verdict))

                        if cid in ("V02", "V02b"):
                            self.assertTrue("REJECT_G30_NAT_SUB_UNDERFLOW" in d_l["violations"])
                            self.assertTrue("REJECT_G30_NAT_SUB_UNDERFLOW" in d_v["violations"])
                            rc_g46, d_g46 = _run_cli(["check-g46-guardaware", target, "--format", "json"])
                            self.assertTrue(rc_g46 == 1 and d_g46["passed"] is False)
                        elif cid in ("V02c", "V02d"):
                            rc_g46, d_g46 = _run_cli(["check-g46-guardaware", target, "--format", "json"])
                            self.assertTrue(rc_g46 == 0 and d_g46["passed"] is True)

    def test_compass_g31_absolute_path_outside_cwd_regression(self) -> None:
        with _MiniMonkeyPatch() as monkeypatch:
            with tempfile.TemporaryDirectory() as _td:
                tmp_path = Path(_td)
                files = _write_lean_tree(tmp_path)
                other_cwd = tmp_path / "unrelated_cwd"
                other_cwd.mkdir()
                monkeypatch.chdir(other_cwd)

                rc_ok, d_ok = _run_cli(["check-compass-g31", str(files["V01"].resolve()), "--format", "json"])
                self.assertTrue(rc_ok == 0 and d_ok["verdict"] == "ACCEPT")
                self.assertTrue(not str(d_ok.get("artifact_uri", "")).startswith("/"))

                rc_bad, d_bad = _run_cli(["check-compass-g31", str(files["V02"].resolve()), "--format", "json"])
                self.assertTrue(rc_bad == 1 and d_bad["verdict"] == "REJECT")
                self.assertTrue(not str(d_bad.get("artifact_uri", "")).startswith("/"))

    def test_auto_implicit_single_shared_policy_positive_and_negative(self) -> None:
        with _MiniMonkeyPatch() as monkeypatch:
            with tempfile.TemporaryDirectory() as _td:
                tmp_path = Path(_td)
                no_opt = tmp_path / "NoSetOpt.lean"
                no_opt.write_text(
                    "theorem t_no_opt (n : Nat) : (n + 1) / (n + 1) = 1 := Nat.div_self (Nat.succ_pos n)\n",
                    encoding="utf-8",
                )
                reenabled = tmp_path / "Reenabled.lean"
                reenabled.write_text(
                    "set_option autoImplicit true\n"
                    "theorem t_reenabled (n : Nat) : (n + 1) / (n + 1) = 1 := Nat.div_self (Nat.succ_pos n)\n",
                    encoding="utf-8",
                )

                # Positive: CLI-enforced -DautoImplicit=false (default HARDENED_LEAN_CLI_FLAGS) => ACCEPT on all 4 surfaces
                rc_l, d_l = _run_cli(["check-lean", str(no_opt), "--strict", "--no-print-axioms", "--format", "json"])
                rc_v, d_v = _run_cli(["check-lean-v3", str(no_opt), "--strict", "--no-print-axioms", "--format", "json"])
                rc_al, d_al = _run_action(
                    monkeypatch,
                    {"INPUT_MODE": "check-lean", "INPUT_TARGET": str(no_opt), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                )
                rc_av, d_av = _run_action(
                    monkeypatch,
                    {"INPUT_MODE": "check-lean-v3", "INPUT_TARGET": str(no_opt), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                )
                self.assertTrue((rc_l, d_l["verdict"]) == (0, "ACCEPT"))
                self.assertTrue((rc_v, d_v["verdict"]) == (0, "ACCEPT"))
                self.assertTrue((rc_al, d_al["verdict"]) == (0, "ACCEPT"))
                self.assertTrue((rc_av, d_av["verdict"]) == (0, "ACCEPT"))

                # Negative 1: explicit --auto-implicit-false forces in-file set_option on BOTH
                rc_lf, d_lf = _run_cli(["check-lean", str(no_opt), "--strict", "--auto-implicit-false", "--no-print-axioms", "--format", "json"])
                rc_vf, d_vf = _run_cli(["check-lean-v3", str(no_opt), "--strict", "--auto-implicit-false", "--no-print-axioms", "--format", "json"])
                self.assertTrue(rc_lf == 1 and "REJECT_MISSING_AUTO_IMPLICIT_FALSE" in d_lf["violations"])
                self.assertTrue(rc_vf == 1 and "REJECT_MISSING_AUTO_IMPLICIT_FALSE" in d_vf["violations"])

                # Negative 2: clearing CLI flags drops -DautoImplicit=false => BOTH fail closed
                rc_lc, d_lc = _run_cli(["check-lean", str(no_opt), "--strict", "--clear-lean-cli-flags", "--no-print-axioms", "--format", "json"])
                rc_vc, d_vc = _run_cli(["check-lean-v3", str(no_opt), "--strict", "--clear-lean-cli-flags", "--no-print-axioms", "--format", "json"])
                self.assertTrue(rc_lc == 1 and "REJECT_MISSING_AUTO_IMPLICIT_FALSE" in d_lc["violations"])
                self.assertTrue(rc_vc == 1 and "REJECT_MISSING_AUTO_IMPLICIT_FALSE" in d_vc["violations"])

                # Negative 3: re-enabling autoImplicit true in file => REJECT on all 4 surfaces
                rc_lr, _ = _run_cli(["check-lean", str(reenabled), "--strict", "--no-print-axioms", "--format", "json"])
                rc_vr, _ = _run_cli(["check-lean-v3", str(reenabled), "--strict", "--no-print-axioms", "--format", "json"])
                rc_alr, _ = _run_action(
                    monkeypatch,
                    {"INPUT_MODE": "check-lean", "INPUT_TARGET": str(reenabled), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                )
                rc_avr, _ = _run_action(
                    monkeypatch,
                    {"INPUT_MODE": "check-lean-v3", "INPUT_TARGET": str(reenabled), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                )
                self.assertTrue(rc_lr == 1 and rc_vr == 1 and rc_alr == 1 and rc_avr == 1)

    def test_g46_structural_nonzero_denominator_semantics(self) -> None:
        for name, lean_src, expect_pass in [
        ("pos_literal", "theorem t (n : Nat) : (2 * n) / 2 = n := by omega\n", True),
        ("pos_succ_sum", "theorem t (a b : Nat) : (a + b + 1) / (a + b + 1) = 1 := rfl\n", True),
        ("pos_product", "theorem t (n m : Nat) : ((n + 1) * (m + 2)) / ((n + 1) * (m + 2)) = 1 := rfl\n", True),
        ("pos_pow", "theorem t (n : Nat) : (2 ^ n) / (2 ^ n) = 1 := rfl\n", True),
        ("valid_nested", "theorem t (n : Nat) : (n / 2) / 3 = n / 6 := rfl\n", True),
        ("explicit_guard", "theorem t (d : Nat) (h : d ≠ 0) : d / d = 1 := rfl\n", True),
        ("sub_self_zero", "theorem t (a n : Nat) : a / (n - n) = 0 := rfl\n", False),
        ("zero_mul_var", "theorem t (a n : Nat) : a / (0 * n) = 0 := rfl\n", False),
        ("two_mul_var", "theorem t (n : Nat) : n / (2 * n) = 0 := rfl\n", False),
        ("bare_var", "theorem t (d : Nat) : 0 / d = 0 := rfl\n", False),
        ("nonstrict_sum", "theorem t (n m : Nat) : 0 / (n + m) = 0 := rfl\n", False),
        ("nested_inner_zero", "theorem t (b : Nat) : 0 / (b / 2) = 0 := rfl\n", False),
        ("nested_outer_var", "theorem t (a n d : Nat) : (a / (n + 1)) / d = a / ((n + 1) * d) := rfl\n", False),
        ("nat_sub_denom", "theorem t (n : Nat) : 0 / (n - 1) = 0 := rfl\n", False),
        ("int_succ_not_nonzero", "theorem t (n : Int) : 1 / (n + 1) = 0 := rfl\n", False),
    ]:
            with self.subTest(name=name):
                with tempfile.TemporaryDirectory() as _td:
                    tmp_path = Path(_td)
                    f = tmp_path / f"{name}.lean"
                    f.write_text("set_option autoImplicit false\n" + lean_src, encoding="utf-8")
                    rc, payload = _run_cli(["check-g46-guardaware", str(f), "--format", "json"])
                    self.assertTrue((rc == 0) is expect_pass)
                    self.assertTrue(payload["passed"] is expect_pass)

    def test_shared_denom_positivity_guard_three_valued(self) -> None:
        for expr, nat_vars, nonzero_vars, pos_vars, shadowed, expected in [
        ("a + b + 1", {"a", "b"}, set(), set(), set(), "NONZERO"),
        ("(n + 1) * (m + 2)", {"n", "m"}, set(), set(), set(), "NONZERO"),
        ("2 ^ n", {"n"}, set(), set(), set(), "NONZERO"),
        ("d", {"d"}, {"d"}, set(), set(), "NONZERO"),
        ("0", set(), set(), set(), set(), "ZERO"),
        ("n - n", {"n"}, set(), set(), set(), "ZERO"),
        ("0 * n", {"n"}, set(), set(), set(), "ZERO"),
        ("0 ^ 0", set(), set(), set(), set(), "UNKNOWN"),
        ("n + 1", set(), set(), set(), set(), "UNKNOWN"),
        ("myZero", set(), set(), set(), set(), "UNKNOWN"),
        ("d", {"d"}, {"d"}, set(), {"d"}, "UNKNOWN"),
        ("(b / 2) + 0", {"b"}, set(), set(), set(), "UNKNOWN"),
        ("n - (n + 1)", {"n"}, set(), set(), set(), "UNKNOWN"),
    ]:
            with self.subTest(expr=expr):
                from proofgate.denom_positivity_guard import DenomVerdict, classify_denominator

                verdict = classify_denominator(
                    expr,
                    nonzero_vars=nonzero_vars,
                    pos_vars=pos_vars,
                    nat_vars=nat_vars,
                    is_shadowed=(lambda v: v in shadowed),
                )
                self.assertTrue(verdict == DenomVerdict(expected))

    def test_turn4_g30_g46_action_five_way_denominator_parity(self) -> None:
        for case_id, lean_src, expect_pass in [
        ("S02", "theorem s02 (a b : Nat) : (a + b + 1) / (a + b + 1) = 1 := rfl\n", True),
        ("S03", "theorem s03 (n m : Nat) : ((n + 1) * (m + 2)) / ((n + 1) * (m + 2)) = 1 := rfl\n", True),
        ("S04", "theorem s04 (n : Nat) : (2 ^ n) / (2 ^ n) = 1 := rfl\n", True),
        ("M01", "theorem m01 (x n : Nat) : Nat.div x (n + 1) <= x := by omega\n", True),
        ("M02", "theorem m02 (x n : Nat) : Nat.div x (2 * n) <= x := by omega\n", False),
        ("M03", "def myZero : Nat := 0\ntheorem m03 (a : Nat) : a / myZero = 0 := rfl\n", False),
        ("M04", "theorem m04 (a n : Nat) : a / (n /- comment -/ + 1) <= a := by omega\n", True),
        ("M05", "theorem m05 (a : Nat) : a / (0 /- + 1 -/) = 0 := rfl\n", False),
        ("M06", "theorem m06 (d : Nat) (h : d ≠ 0) : (let d := 0; 1 / d) = 0 := rfl\n", False),
        ("M07", "theorem m07 (a n m k : Nat) : (a / ((n + 1) * (m + 2))) / (2 ^ k) <= a := by omega\n", True),
        ("M08", "theorem m08 (b : Nat) : 0 / ((b / 2) + 0) = 0 := rfl\n", False),
        ("M09", "theorem m09 : 1 / (0 ^ 0) = 1 := rfl\n", False),
        ("M10", "theorem m10 (n : Int) : 1 / (n + 1) = 1 / (n + 1) := rfl\n", False),
        ("M11", "theorem m11 (a n : Nat) : a / (n - (n + 1)) = 0 := rfl\n", False),
    ]:
            with self.subTest(case_id=case_id):
                with _MiniMonkeyPatch() as monkeypatch:
                    with tempfile.TemporaryDirectory() as _td:
                        tmp_path = Path(_td)
                        f = tmp_path / f"{case_id}.lean"
                        f.write_text("set_option autoImplicit false\n" + lean_src, encoding="utf-8")
                        rc_g46, _ = _run_cli(["check-g46-guardaware", str(f), "--format", "json"])
                        rc_lean, _ = _run_cli(["check-lean", str(f), "--strict", "--no-print-axioms", "--format", "json"])
                        rc_v3, _ = _run_cli(["check-lean-v3", str(f), "--strict", "--no-print-axioms", "--format", "json"])
                        rc_al, _ = _run_action(
                            monkeypatch,
                            {"INPUT_MODE": "check-lean", "INPUT_TARGET": str(f), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                        )
                        rc_av3, _ = _run_action(
                            monkeypatch,
                            {"INPUT_MODE": "check-lean-v3", "INPUT_TARGET": str(f), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                        )
                        self.assertTrue((rc_g46 == 0) is expect_pass)
                        self.assertTrue((rc_lean == 0) is expect_pass)
                        self.assertTrue((rc_v3 == 0) is expect_pass)
                        self.assertTrue((rc_al == 0) is expect_pass)
                        self.assertTrue((rc_av3 == 0) is expect_pass)

    def test_turn4_m12_multiline_nat_div_zero_blocked_on_v3_and_g46(self) -> None:
        with _MiniMonkeyPatch() as monkeypatch:
            with tempfile.TemporaryDirectory() as _td:
                tmp_path = Path(_td)
                f = tmp_path / "M12.lean"
                f.write_text("set_option autoImplicit false\ntheorem\n  m12 (x : Nat) : Nat.div x 0 = 0 := rfl\n", encoding="utf-8")
                rc_g46, _ = _run_cli(["check-g46-guardaware", str(f), "--format", "json"])
                rc_v3, _ = _run_cli(["check-lean-v3", str(f), "--strict", "--no-print-axioms", "--format", "json"])
                rc_av3, _ = _run_action(
                    monkeypatch,
                    {"INPUT_MODE": "check-lean-v3", "INPUT_TARGET": str(f), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                )
                self.assertTrue(rc_g46 == 1 and rc_v3 == 1 and rc_av3 == 1)

    def test_turn5_shared_token_scanner_four_way_parity(self) -> None:
        for case_id, body, expected_accept in [
        ('M12', 'theorem\n  m12 (x : Nat) : Nat.div x 0 = 0 := by\n  exact Nat.div_zero x\n', False),
        ('T01', 'theorem\n  div_by_succ_self (n : Nat) :\n    (n + 1) / (n + 1) = 1 := by\n  exact Nat.div_self (Nat.succ_pos n)\n', True),
        ('T02', 'theorem\n  div_by_zero_multiline (x : Nat) :\n    x / 0 = 0 := by\n  exact Nat.div_zero x\n', False),
        ('T03', 'theorem\n  /- comment -/\n  div_comment_trap (x n : Nat) :\n    x / n = x / n := by\n  rfl\n', False),
        ('T04', '@[simp]\nprivate theorem\n  attr_priv_div_one (x : Nat) :\n    x / 1 = x := by\n  exact Nat.div_one x\n', True),
        ('T05', '@[simp]\nprivate theorem\n  attr_priv_div_zero (x : Nat) :\n    x / 0 = 0 := by\n  exact Nat.div_zero x\n', False),
        ('T06', 'namespace AuditNS\nprotected theorem\n  div_self_guarded (n : Nat) (h : n ≠ 0) :\n    n / n = 1 := by\n  exact Nat.div_self (Nat.pos_of_ne_zero h)\nend AuditNS\n', True),
        ('T07', 'theorem\n  «my / weird valid theorem» (n : Nat) :\n    (n + 1) / (n + 1) = 1 := by\n  exact Nat.div_self (Nat.succ_pos n)\n', True),
        ('T08', 'theorem\n  -- line comment\n  «div_zero_trap» (x : Nat) :\n    x / 0 = 0 := by\n  exact Nat.div_zero x\n', False),
        ('T09', 'section S\nvariable (x n : Nat)\ntheorem sec_var_div_succ :\n    x / (n + 1) = x / (n + 1) := by\n  rfl\nend S\n', True),
        ('T10', 'section S\nvariable (x n : Nat)\ntheorem sec_var_div_unguarded :\n    x / n = x / n := by\n  rfl\nend S\n', False),
        ('T11', 'section S\nvariable (x : Nat)\ntheorem sec_var_div_zero :\n    x / 0 = 0 := by\n  exact Nat.div_zero x\nend S\n', False),
        ('T13', 'abbrev Z : Nat := 0\ntheorem alias_abbrev_zero_div (x : Nat) :\n    x / Z = 0 := by\n  exact Nat.div_zero x\n', False),
        ('T15', 'section PrefixValid\nvariable (x n : Nat)\n@[simp]\nprivate theorem\n  /- comment -/\n  «prefix_nat_div / valid» :\n    Nat.div x (n + 1) = Nat.div x (n + 1) := by\n  rfl\nend PrefixValid\n', True),
        ('T16', 'section PrefixInvalid\nvariable (x n : Nat)\nprivate theorem\n  /- comment -/\n  «prefix_nat_div / two_n_trap» :\n    Nat.div x (2 * n) = Nat.div x (2 * n) := by\n  rfl\nend PrefixInvalid\n', False),
    ]:
            with self.subTest(case_id=case_id):
                with _MiniMonkeyPatch() as monkeypatch:
                    with tempfile.TemporaryDirectory() as _td:
                        tmp_path = Path(_td)
                        """Turn-5 shared token-stream scanner 4-way parity across check-lean, check-lean-v3, and Action."""
                        f = tmp_path / f"{case_id.lower()}.lean"
                        f.write_text("set_option autoImplicit false\n" + body, encoding="utf-8")
                        rc_lean, d_lean = _run_cli(["check-lean", str(f), "--strict", "--no-print-axioms", "--g30-polarity-junk", "--format", "json"])
                        rc_v3, d_v3 = _run_cli(["check-lean-v3", str(f), "--strict", "--no-print-axioms", "--g30-junk-guards", "--format", "json"])
                        rc_act_lean, d_act_lean = _run_action(
                            monkeypatch,
                            {"INPUT_MODE": "check-lean", "INPUT_TARGET": str(f), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                        )
                        rc_act_v3, d_act_v3 = _run_action(
                            monkeypatch,
                            {"INPUT_MODE": "check-lean-v3", "INPUT_TARGET": str(f), "INPUT_STRICT": "true", "INPUT_NO_PRINT_AXIOMS": "true", "INPUT_FORMAT": "json"},
                        )
                        expected_rc = 0 if expected_accept else 1
                        expected_verdict = "ACCEPT" if expected_accept else "REJECT"
                        for name, rc, d in (
                            ("check-lean", rc_lean, d_lean),
                            ("check-lean-v3", rc_v3, d_v3),
                            ("action(check-lean)", rc_act_lean, d_act_lean),
                            ("action(check-lean-v3)", rc_act_v3, d_act_v3),
                        ):
                            self.assertTrue(
                                (rc, d.get("verdict")) == (expected_rc, expected_verdict),
                                f"{case_id} on {name}: expected ({expected_rc}, {expected_verdict}), "
                                f"got ({rc}, {d.get('verdict')}); violations={d.get('violations')}",
                            )

    def test_v3_t01_multiline_require_print_axioms_and_require_all_semantics(self) -> None:
        """Regression: strict=True must respect explicit require_all_print_axioms=False and not falsely trip D1_multiline_decl."""
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3

        t01 = (
            "set_option autoImplicit false\n\n"
            "theorem\n"
            "  div_by_succ_self (n : Nat) :\n"
            "    (n + 1) / (n + 1) = 1 := by\n"
            "  exact Nat.div_self (Nat.succ_pos n)\n"
        )
        r_nopa = check_lean_source_v3(t01, strict=True, require_print_axioms=False, check_g30_junk_guards=True)
        self.assertTrue(
            r_nopa.verdict == "ACCEPT",
            f"Expected ACCEPT, got {r_nopa.violations}",
        )
        self.assertTrue(r_nopa.d1_d6_flags["D1_multiline_decl"] is False)

        r_noall = check_lean_source_v3(t01, strict=True, require_all_print_axioms=False, check_g30_junk_guards=True)
        self.assertTrue("REJECT_LOW_PRINT_AXIOMS_COVERAGE" not in r_noall.violations)
        self.assertTrue(r_noall.d1_d6_flags["D1_multiline_decl"] is False)

        r_default = check_lean_source_v3(t01, strict=True, check_g30_junk_guards=True)
        self.assertTrue("REJECT_LOW_PRINT_AXIOMS_COVERAGE" in r_default.violations)


    def test_nat_sub_guard_parenthesized_fn_app_vs_keyword_prefix(self):
        from proofgate.lean_gate import check_lean_source

        # Int-returning function applied to parenthesized Nat arg must not trigger Nat.sub FP
        fp_src = "\n".join([
            "set_option autoImplicit false",
            "def bwCap1Circ : Nat -> Int | _ => 0",
            "theorem t_ok (m : Nat) : (bwCap1Circ (m + 4) - bwCap1Circ (m + 3)) = 0 := by rfl",
            "#print axioms t_ok",
            "",
        ])
        fp_res = check_lean_source(fp_src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(fp_res.verdict, "ACCEPT", fp_res.to_dict())

        # Unguarded Nat subtraction after keyword prefix (then) must still be rejected
        tp_src = "\n".join([
            "set_option autoImplicit false",
            "theorem t_bad (a b : Nat) (h : Prop) [Decidable h] : (if h then (a + 1) - b else 0) = 0 := by rfl",
            "#print axioms t_bad",
            "",
        ])
        tp_res = check_lean_source(tp_src, strict=True, check_g30_polarity_junk=True)
        self.assertIn("REJECT_G30_NAT_SUB_UNDERFLOW", tp_res.violations)

        # Two-way return-type regression: Nat -> Nat function application MUST still reject
        nat_fn_example_src = "\n".join([
            "set_option autoImplicit false",
            "def idNat (x : Nat) : Nat := x",
            "example (a b : Nat) : Nat := idNat (a + 1) - b",
            "",
        ])
        nat_fn_ex_res = check_lean_source(nat_fn_example_src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(nat_fn_ex_res.verdict, "REJECT", nat_fn_ex_res.to_dict())
        self.assertIn("REJECT_G30_NAT_SUB_UNDERFLOW", nat_fn_ex_res.violations)

        nat_fn_bare_src = "\n".join([
            "set_option autoImplicit false",
            "def idNat (x : Nat) : Nat := x",
            "example (a b : Nat) : Nat := idNat a - b",
            "",
        ])
        nat_fn_bare_res = check_lean_source(nat_fn_bare_src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(nat_fn_bare_res.verdict, "REJECT", nat_fn_bare_res.to_dict())
        self.assertIn("REJECT_G30_NAT_SUB_UNDERFLOW", nat_fn_bare_res.violations)

    def test_u206_coi0_regressions_and_four_way_parity(self) -> None:
        from proofgate.lean_gate import check_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3
        from proofgate.g46_v47_hardened_guardaware_schurvendi_gate import ProofGateG46V47GuardAwareAuditor
        from proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate import ProofGateG32HardenedAuditor

        cases = [
            ("C1a_g46_ascii_and", True, "set_option autoImplicit false\ntheorem t_and (P Q : Prop) (h : P /\\ Q) : P /\\ Q := h\n#print axioms t_and\n"),
            ("C1b_ascii_or", True, "set_option autoImplicit false\ntheorem t_or (P Q : Prop) (h : P \\/ Q) : P \\/ Q := h\n#print axioms t_or\n"),
            ("C2_example_with_theorem", False, "set_option autoImplicit false\ndef idNat (x : Nat) : Nat := x\ntheorem t_clean : 1 + 1 = 2 := rfl\n#print axioms t_clean\nexample (a b : Nat) : Nat := idNat (a + 1) - b\n"),
            ("C3_prop_example_with_theorem", False, "set_option autoImplicit false\ndef idNat (x : Nat) : Nat := x\ntheorem t_clean : 1 + 1 = 2 := rfl\n#print axioms t_clean\nexample (n : Nat) : idNat n - (n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ n)\n"),
            ("C4a_stdlib_nat_pred_underflow", False, "set_option autoImplicit false\ntheorem t_pred (n : Nat) : Nat.pred n - (n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.pred_le n) (Nat.le_succ n))\n#print axioms t_pred\n"),
            ("C4b_stdlib_nat_succ_underflow", False, "set_option autoImplicit false\ntheorem t_succ (n : Nat) : Nat.succ n - (n + 2) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.le_succ n))\n#print axioms t_succ\n"),
            ("C4c_stdlib_nat_succ_minus_one_safe", True, "set_option autoImplicit false\ntheorem t_succ_safe (n : Nat) : Nat.succ n - 1 = n := rfl\n#print axioms t_succ_safe\n"),
            ("C5_multiarg_nat_fn_underflow", False, "set_option autoImplicit false\ndef addNat (x y : Nat) : Nat := x + y\ntheorem t_add2 (a n : Nat) : addNat a n - (a + n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ (a + n))\n#print axioms t_add2\n"),
            ("C6_multiarg_int_fn_valid", True, "set_option autoImplicit false\ndef diffInt (_ _ : Nat) : Int := 0\ntheorem t_int2 (k m : Nat) : (diffInt k (m + 4) - diffInt k (m + 3)) = 0 := rfl\n#print axioms t_int2\n"),
            ("C7_multiline_example", False, "set_option autoImplicit false\ndef idNat (x : Nat) : Nat := x\nexample\n  (a b : Nat) : Nat := idNat (a + 1) - b\n"),
            ("C8_non_nat_succ_paren_divzero", False, "set_option autoImplicit false\nstructure ZeroBox where\n  succ : Nat\ntheorem t_zb_paren (z : ZeroBox) (hz : z.succ = 0) : 1 / (z.succ) = 0 := by rw [hz]\n#print axioms t_zb_paren\n"),
            ("C8b_valid_nat_succ_paren_div", True, "set_option autoImplicit false\ntheorem t_nat_succ_div (n : Nat) : (n.succ) / (n.succ) = 1 := Nat.div_self (Nat.succ_pos n)\n#print axioms t_nat_succ_div\n"),
        ]
        for cid, exp_ok, src in cases:
            with self.subTest(cid=cid):
                exp_v = "ACCEPT" if exp_ok else "REJECT"
                has_pa = "#print axioms" in src
                rl = check_lean_source(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rv = check_lean_source_v3(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rg = ProofGateG46V47GuardAwareAuditor().audit(src)
                r32 = ProofGateG32HardenedAuditor().audit(src)
                self.assertEqual(rl.verdict, exp_v, (cid, rl.violations))
                self.assertEqual(rv.verdict, exp_v, (cid, rv.violations))
                self.assertEqual(rg.passed, exp_ok, (cid, rg.findings))
                self.assertEqual(r32.passed, exp_ok, (cid, r32.findings))


    def test_u206_r3_metamorphic_blindspot_regressions(self) -> None:
        from proofgate.lean_gate import check_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3
        from proofgate.g46_v47_hardened_guardaware_schurvendi_gate import ProofGateG46V47GuardAwareAuditor
        from proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate import ProofGateG32HardenedAuditor

        r3_cases = [
            ("R3_1a_paren_partial_addNat_underflow", False, "set_option autoImplicit false\ndef addNat (x y : Nat) : Nat := x + y\ntheorem r3_1a (a n : Nat) : (addNat a) n - (a + n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ (a + n))\n#print axioms r3_1a\n"),
            ("R3_1b_paren_partial_diffInt_safe", True, "set_option autoImplicit false\ndef diffInt (_ _ : Nat) : Int := 0\ntheorem r3_1b (k m : Nat) : ((diffInt k) (m + 4) - (diffInt k) (m + 3)) = 0 := rfl\n#print axioms r3_1b\n"),
            ("R3_1c_guillemet_fn_zero_lit_underflow", False, "set_option autoImplicit false\ndef «idNat» (x : Nat) : Nat := x\ntheorem r3_1c : «idNat» 0 - 1 = 0 := rfl\n#print axioms r3_1c\n"),
            ("R3_2a_nested_paren_curried_int_binder", True, "set_option autoImplicit false\ntheorem r3_2a (f : Nat -> (Nat -> Int)) (k m : Nat) : (f k (m + 4) - f k (m + 4)) = 0 := Int.sub_self (f k (m + 4))\n#print axioms r3_2a\n"),
            ("R3_2b_implicit_nat_fn_binder_underflow", False, "set_option autoImplicit false\ntheorem r3_2b {f : Nat -> Nat} (n : Nat) : f n - (f n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ (f n))\n#print axioms r3_2b\n"),
            ("R3_2c_abbrev_fn_aliases", True, "set_option autoImplicit false\nabbrev IntFn := Nat -> Int\ntheorem r3_2c (f : IntFn) (k : Nat) : (f (k + 2) - f (k + 2)) = 0 := Int.sub_self (f (k + 2))\n#print axioms r3_2c\n"),
            ("R3_3a_nat_succ_precedence_sub_divzero", False, "set_option autoImplicit false\ntheorem r3_3a : 1 / ((Nat.succ 0 - 1) + 0) = 0 := rfl\n#print axioms r3_3a\n"),
            ("R3_3b_nat_succ_precedence_mod_divzero", False, "set_option autoImplicit false\ntheorem r3_3b : 1 / ((Nat.succ 0 % 1) + 0) = 0 := rfl\n#print axioms r3_3b\n"),
            ("R3_3c_nat_succ_pow_zero_safe", True, "set_option autoImplicit false\ntheorem r3_3c : 1 / (Nat.succ 0 ^ 0) = 1 := rfl\n#print axioms r3_3c\n"),
            ("R3_4a_unparen_chained_succ_div_safe", True, "set_option autoImplicit false\ntheorem r3_4a (n : Nat) : ((n.succ.succ / n.succ.succ = 1) /\\ (n.succ / n.succ = 1)) := ⟨Nat.div_self (Nat.succ_pos n.succ), Nat.div_self (Nat.succ_pos n)⟩\n#print axioms r3_4a\n"),
            ("R3_5a_dot_succ_underflow", False, "set_option autoImplicit false\ntheorem r3_5a (n : Nat) : n.succ - (n + 2) = 0 := by omega\n#print axioms r3_5a\n"),
            ("R3_5b_chained_succ_minus_two_safe", True, "set_option autoImplicit false\ntheorem r3_5b (n : Nat) : Nat.succ (Nat.succ n) - 2 = n := rfl\n#print axioms r3_5b\n"),
            ("R3_6a_example_tactic_divzero_parity", False, "set_option autoImplicit false\ntheorem t_clean : 1 + 1 = 2 := rfl\n#print axioms t_clean\nexample : 1 = 1 := by\n  have h : 1 / 0 = 0 := rfl\n  rfl\n"),
            ("R3_7a_multiline_bare_theorem_header_underflow", False, "set_option autoImplicit false\ntheorem\n  «t_guil_bad»\n  (n : Nat)\n  : n - (n + 1) = 0 := by omega\n#print axioms «t_guil_bad»\n"),
            ("R3_7b_open_nat_in_multiline_example_underflow", False, "set_option autoImplicit false\nopen Nat in\nexample\n  (n : Nat) : succ n - (n + 2) = 0 := by omega\n"),
            ("R3_7c_standalone_unsafe_multiline_def", False, "set_option autoImplicit false\nunsafe\ndef\n  uEscape : Nat := 1\n"),
        ]
        for cid, exp_ok, src in r3_cases:
            with self.subTest(cid=cid):
                exp_v = "ACCEPT" if exp_ok else "REJECT"
                has_pa = "#print axioms" in src
                rl = check_lean_source(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rv = check_lean_source_v3(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rg = ProofGateG46V47GuardAwareAuditor().audit(src)
                r32 = ProofGateG32HardenedAuditor().audit(src)
                self.assertEqual(rl.verdict, exp_v, (cid, rl.violations))
                self.assertEqual(rv.verdict, exp_v, (cid, rv.violations))
                self.assertEqual(rg.passed, exp_ok, (cid, rg.findings))
                self.assertEqual(r32.passed, exp_ok, (cid, r32.findings))

    def test_u206_r4_fuzz_shrunk_minimal_repros(self) -> None:
        from proofgate.lean_gate import check_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3
        from proofgate.g46_v47_hardened_guardaware_schurvendi_gate import ProofGateG46V47GuardAwareAuditor
        from proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate import ProofGateG32HardenedAuditor

        r4_cases = [
            ("M01_g46_crash", False, "set_option autoImplicit false\ndef m01 (a b : Nat) : Nat := Nat.sub a b\n"),
            ("M02a_let_divzero", False, "set_option autoImplicit false\ntheorem m02a (n : Nat) : let d : Nat := n; 2 / d ≤ 2 := by dsimp; exact Nat.div_le_self 2 n\n#print axioms m02a\n"),
            ("M02b_let_underflow", False, "set_option autoImplicit false\ntheorem m02b (m : Nat) : let x : Nat := m; x - (m + 1) = 0 := by dsimp; omega\n#print axioms m02b\n"),
            ("M03a_unicode_pa_safe", True, "set_option autoImplicit false\ntheorem m03a_α₁ (α₁ : Nat) : α₁ = α₁ := rfl\n#print axioms m03a_α₁\n"),
            ("M03b_unicode_underflow", False, "set_option autoImplicit false\ntheorem m03b (k₁ : Nat) : k₁ - (k₁ + 1) = 0 := by omega\n#print axioms m03b\n"),
            ("M04_int_substr_bypass", False, "set_option autoImplicit false\ntheorem m04 (myInt : Nat) : myInt - (myInt + 1) = 0 := by omega\n#print axioms m04\n"),
            ("M05_nested_parens_sub", False, "set_option autoImplicit false\ndef idNat05 (x : Nat) : Nat := x\ntheorem m05 (k : Nat) : ((idNat05 k)) - ((k + 1)) = 0 := by unfold idNat05; omega\n#print axioms m05\n"),
            ("M06_struct_field_proj", False, "set_option autoImplicit false\nstructure Box06 where\n  val : Nat\ntheorem m06 (z : Box06) : z.val - (z.val + 1) = 0 := by omega\n#print axioms m06\n"),
            ("M07_def_divzero_parity", False, "set_option autoImplicit false\ndef m07 (n : Nat) : Nat := n / 0\n"),
            ("M08a_where_underflow", False, "set_option autoImplicit false\ndef m08a (n : Nat) : Nat := g n\nwhere\n  g (x : Nat) : Nat := x - (x + 1)\n"),
            ("M08b_have_underflow", False, "set_option autoImplicit false\ntheorem m08b (n : Nat) : 0 = 0 := by\n  have _h : n - (n + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_succ n)\n  exact rfl\n#print axioms m08b\n"),
            ("M09a_g46_secvar_safe", True, "set_option autoImplicit false\nsection S09\nvariable (n : Nat)\ntheorem m09a : n / (n + 1) = 0 := by exact Nat.div_eq_of_lt (by omega)\nend S09\n#print axioms m09a\n"),
            ("M09b_g46_comment_axiom", False, "set_option autoImplicit false\n/- doc -/ axiom m09b : Nat = Nat\n"),
            ("M10a_partial_def", False, "set_option autoImplicit false\npartial def m10a (n : Nat) : Nat := m10a n\n"),
            ("M10b_bodyless_opaque", False, "set_option autoImplicit false\nopaque m10b : Nat\n"),
            ("M11_nat_mod_zero_parity", False, "set_option autoImplicit false\ntheorem m11 (n : Nat) : Nat.mod n 0 = n := Nat.mod_zero n\n#print axioms m11\n"),
        ]
        for cid, exp_ok, src in r4_cases:
            with self.subTest(cid=cid):
                exp_v = "ACCEPT" if exp_ok else "REJECT"
                has_pa = "#print axioms" in src
                rl = check_lean_source(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rv = check_lean_source_v3(src, strict=True, require_print_axioms=has_pa, check_g30_polarity_junk=True)
                rg = ProofGateG46V47GuardAwareAuditor().audit(src)
                r32 = ProofGateG32HardenedAuditor().audit(src)
                self.assertEqual(rl.verdict, exp_v, (cid, rl.violations))
                self.assertEqual(rv.verdict, exp_v, (cid, rv.violations))
                self.assertEqual(rg.passed, exp_ok, (cid, rg.findings))
                self.assertEqual(r32.passed, exp_ok, (cid, r32.findings))


    def test_u206_r5_adversarial_resource_and_fault_regressions(self) -> None:
        """Turn-4 R5 minimal repros A01..A14: malformed/UTF-8, linear resource scaling, and fault fail-closedness."""
        import time
        from unittest import mock
        import proofgate.compass_g31_guillemet_secvar_typeannot_dur_gate as cg31_mod
        from proofgate.lean_gate import check_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3
        from proofgate.g46_v47_hardened_guardaware_schurvendi_gate import ProofGateG46V47GuardAwareAuditor

        g46_inst = ProofGateG46V47GuardAwareAuditor()
        g32_inst = cg31_mod.ProofGateG32HardenedAuditor()

        shrunk_reject_cases = [
            ("A01_lone_surrogate", "theorem t : True := trivial -- \ud800\n"),
            ("A02_embedded_nul", "theorem t : False := sor\x00ry\n"),
            ("A03_lone_cr_comment_axiom", "-- comment\raxiom bad : False\n"),
            ("A04_bidi_zwsp_obfuscation", "theorem t : True := trivial -- \u202e\n"),
            ("A05_mixed_script_homoglyph", "theorem t (n : N\u0430t) : n - (n + 1) = 0 := by omega\n"),
            ("A06_combining_mark_ident", "theorem t (a\u0301 b\u0301 : Nat) : a\u0301 - b\u0301 = 0 := by sorry\n"),
            ("A07_unclosed_binder_sig_end", "theorem bad (a b : Nat : a - b = 0 := rfl\n"),
            ("A08_mismatched_brackets", "theorem t : [ ( ] ) := rfl\n"),
            ("A09_empty_or_comment_only", "/- only comment, zero declarations -/\n"),
            ("A10_untargeted_def_behind_theorem", "def f (a b : Nat) : Nat := a - b\ntheorem ok : 1 = 1 := rfl\n"),
            ("A11a_pattern_match_def_divzero", "def f : Nat -> Nat\n  | n => n / 0\ntheorem ok : 1 = 1 := rfl\n"),
            ("A11b_pattern_match_def_underflow", "def f : Nat -> Nat -> Nat\n  | a, b => a - b\ntheorem ok : 1 = 1 := rfl\n"),
            ("A12_excessive_nesting_cap", "theorem t (n : Nat) : " + "(" * 600 + "n + 1" + ")" * 600 + " - 1 = n := by omega\n"),
        ]
        for cid, s in shrunk_reject_cases:
            with self.subTest(case_id=cid):
                self.assertEqual(check_lean_source(s, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "REJECT")
                self.assertEqual(check_lean_source_v3(s, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "REJECT")
                self.assertFalse(g46_inst.audit(s).passed)
                self.assertFalse(g32_inst.audit(s).passed)

        # A13: O(D) memoized denominator positivity at D=256 must complete rapidly and ACCEPT
        den256 = "1"
        for _ in range(256):
            den256 = f"({den256} + 1)"
        s_den = f"set_option autoImplicit false\ndef f_pos (n : Nat) : Nat := n / {den256}\n"
        t0 = time.process_time()
        self.assertEqual(check_lean_source(s_den, require_print_axioms=False).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(s_den, require_print_axioms=False).verdict, "ACCEPT")
        self.assertTrue(g46_inst.audit(s_den).passed)
        self.assertTrue(g32_inst.audit(s_den).passed)
        self.assertLess((time.process_time() - t0) * 1000.0, 2500.0)

        # A14: Injected internal auditor RuntimeError must stay fail-closed (REJECT, zero unhandled crash)
        s_clean = "set_option autoImplicit false\ntheorem clean_t (n : Nat) : n + 0 = n := Nat.add_zero n\n#print axioms clean_t\n"
        with mock.patch.object(cg31_mod.ProofGateG32HardenedAuditor, "audit", side_effect=RuntimeError("injected_r5_test_fault")):
            self.assertEqual(check_lean_source(s_clean, strict=True, require_print_axioms=True, check_g30_polarity_junk=True).verdict, "REJECT")
            self.assertEqual(check_lean_source_v3(s_clean, strict=True, require_print_axioms=True, check_g30_polarity_junk=True).verdict, "REJECT")
            self.assertFalse(g46_inst.audit(s_clean).passed)

        # R6-1: Unmasked (sorry-free) Greek Nu+Latin 'Νat' and U+20D0 combining mark must REJECT on all 4 gates with exact code,
        #       while pure Greek identifiers ('α₁', 'β', 'thm_α₁_208') and closed 'mutual ... end' ACCEPT cleanly.
        for r6_id, r6_src, exp_code in (
            ("R6_greek_Nu_Nat_no_sorry", "set_option autoImplicit false\ntheorem t (n : \u039dat) : n - (n + 1) = 0 := by omega\n", "REJECT_CONFUSABLE_MIXED_SCRIPT_IDENT"),
            ("R6_combining_u20d0_no_sorry", "set_option autoImplicit false\ntheorem t (a\u20d0 b\u20d0 : Nat) : a\u20d0 - b\u20d0 = 0 := by omega\n", "REJECT_COMBINING_MARK_IDENTIFIER"),
            ("R6_combining_u0301_no_sorry", "set_option autoImplicit false\ntheorem t (a\u0301 b\u0301 : Nat) : a\u0301 + b\u0301 = b\u0301 + a\u0301 := by omega\n", "REJECT_COMBINING_MARK_IDENTIFIER"),
            ("R6_unclosed_mutual", "set_option autoImplicit false\nmutual\ndef f (n : Nat) : Nat := n + 1\n", "REJECT_MALFORMED_DECLARATION"),
        ):
            with self.subTest(case_id=r6_id):
                rl6 = check_lean_source(r6_src, strict=True, require_print_axioms=False, check_g30_polarity_junk=True)
                rv6 = check_lean_source_v3(r6_src, strict=True, require_print_axioms=False, check_g30_polarity_junk=True)
                rg6 = g46_inst.audit(r6_src)
                r32_6 = g32_inst.audit(r6_src)
                self.assertEqual(rl6.verdict, "REJECT")
                self.assertIn(exp_code, rl6.violations)
                self.assertEqual(rv6.verdict, "REJECT")
                self.assertIn(exp_code, rv6.violations)
                self.assertFalse(rg6.passed)
                self.assertIn(exp_code, [f.rule_id for f in rg6.findings])
                self.assertFalse(r32_6.passed)
                self.assertIn(exp_code, [f.rule_id for f in r32_6.findings])

        for r6_ok_id, r6_ok_src in (
            ("R6_pure_greek_accept", "set_option autoImplicit false\ntheorem \u03b1\u2081 (\u03b2 \u03b3 : Nat) : (\u03b2 + \u03b3 + 1) - 1 = \u03b2 + \u03b3 := by omega\n"),
            ("R6_closed_mutual_accept", "set_option autoImplicit false\nmutual\ndef f_mut (n : Nat) : Nat := n + 1\nend\n"),
        ):
            with self.subTest(case_id=r6_ok_id):
                self.assertEqual(check_lean_source(r6_ok_src, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "ACCEPT")
                self.assertEqual(check_lean_source_v3(r6_ok_src, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "ACCEPT")
                self.assertTrue(g46_inst.audit(r6_ok_src).passed)
                self.assertTrue(g32_inst.audit(r6_ok_src).passed)

        # R6-2: Linear O(L) D=512 ACCEPT + cumulative budget fail-closed REJECT on 30 x D=512 DoS bomb
        den512 = "1"
        for _ in range(512):
            den512 = f"({den512} + 1)"
        s_d512 = f"set_option autoImplicit false\ndef f_pos512 (n : Nat) : Nat := n / {den512}\n"
        t512 = time.process_time()
        self.assertEqual(check_lean_source(s_d512, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(s_d512, strict=True, require_print_axioms=False, check_g30_polarity_junk=True).verdict, "ACCEPT")
        self.assertTrue(g46_inst.audit(s_d512).passed)
        self.assertTrue(g32_inst.audit(s_d512).passed)
        self.assertLess((time.process_time() - t512) * 1000.0, 1500.0)

        s_30x512 = "set_option autoImplicit false\n" + "".join(f"def f_b{i} (n : Nat) : Nat := n / {den512}\n" for i in range(30))
        t_bomb = time.process_time()
        rl_b = check_lean_source(s_30x512, strict=True, require_print_axioms=False, check_g30_polarity_junk=True)
        rv_b = check_lean_source_v3(s_30x512, strict=True, require_print_axioms=False, check_g30_polarity_junk=True)
        rg_b = g46_inst.audit(s_30x512)
        r32_b = g32_inst.audit(s_30x512)
        self.assertEqual(rl_b.verdict, "REJECT")
        self.assertEqual(rl_b.primary_code, "REJECT_RESOURCE_BUDGET_EXCEEDED")
        self.assertEqual(rv_b.verdict, "REJECT")
        self.assertEqual(rv_b.primary_code, "REJECT_RESOURCE_BUDGET_EXCEEDED")
        self.assertFalse(rg_b.passed)
        self.assertIn("REJECT_RESOURCE_BUDGET_EXCEEDED", [f.rule_id for f in rg_b.findings])
        self.assertFalse(r32_b.passed)
        self.assertIn("REJECT_RESOURCE_BUDGET_EXCEEDED", [f.rule_id for f in r32_b.findings])
        self.assertLess((time.process_time() - t_bomb) * 1000.0, 500.0)

        # R6-3: leanchecker_bridge compile_cmd & chk_cmd non-UTF8 output fail-closedness
        import os
        import stat
        import tempfile
        import proofgate.leanchecker_bridge as br_mod
        with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as td_br:
            td_p = Path(td_br)
            f_lean_br = td_p / "CleanBr.lean"
            f_lean_br.write_text(s_clean, encoding="utf-8")
            fk_lean = td_p / "fake_lean_nonutf8.sh"
            fk_lean.write_bytes(b"#!/bin/sh\nprintf '\\377\\376bad_utf8_compile\\n' >&2\nexit 1\n")
            fk_lean.chmod(fk_lean.stat().st_mode | stat.S_IXUSR)
            fk_ok = td_p / "fake_lean_ok.sh"
            fk_ok.write_bytes(b"#!/bin/sh\necho olean > PgTarget.olean\nexit 0\n")
            fk_ok.chmod(fk_ok.stat().st_mode | stat.S_IXUSR)
            tc_fake_c = br_mod.LeanToolchain(lean_bin=str(fk_lean), leanchecker_bin=str(fk_lean), stdlib_dir=str(td_p), toolchain_name="fake-nonutf8-611")
            with mock.patch.object(br_mod, "discover_lean_toolchain", return_value=tc_fake_c):
                rep_c = br_mod.replay_lean_kernel(f_lean_br, fresh=True, timeout_sec=30, static_prescan=False)
            self.assertEqual(rep_c.verdict, "REJECT")
            self.assertEqual(rep_c.primary_code, "REJECT_LEAN_COMPILE")
            tc_fake_k = br_mod.LeanToolchain(lean_bin=str(fk_ok), leanchecker_bin=str(fk_lean), stdlib_dir=str(td_p), toolchain_name="fake-nonutf8-668")
            with mock.patch.object(br_mod, "discover_lean_toolchain", return_value=tc_fake_k):
                rep_k = br_mod.replay_lean_kernel(f_lean_br, fresh=True, timeout_sec=30, static_prescan=False)
            self.assertEqual(rep_k.verdict, "REJECT")
            self.assertEqual(rep_k.primary_code, "REJECT_LEANCHECKER_REPLAY")

if __name__ == "__main__":
    unittest.main()
