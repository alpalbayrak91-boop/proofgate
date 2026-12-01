"""CLI Subcommand Registry & TRT-EF93A815 Branch-Slug Regression Gate."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import re
import unittest
from unittest import mock

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.cli import validate_unique_feat_branch_slug

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

REQUIRED_CLI_SUBCOMMANDS = (
    "check-lean",
    "check-lean-v3",
    "check-ast",
    "check-ast-v3",
    "check-reporeuse",
    "check-clique-unroll",
    "check-g77",
    "check-harness-rpc-durable",
    "check-sfdr-v210",
    "diff-lean",
    "merkle-root",
    "slsa-attest",
    "check-slsa-merkle-v2",
    "eval-agents",
    "check-kernel",
    "check-pg34-ci-v2",
    "pg34-v4",
    "check-substance",
    "check-trajectory",
    "check-g46-guardaware",
    "check-decl-axiom-parity",
    "check-parity-v8",
    "check-g72",
    "check-ast-ffsm",
    "check-lsvas",
    "check-compass-g31",
    "check-rover-tw4",
    "check-loader-vacuous-skip",
    "check-meta-v2",
    "check-lean-deadend",
)


class TestCliSubcommandRegistry(unittest.TestCase):
    def test_required_subcommands_registered_in_cli(self) -> None:
        cli_src = (REPO_ROOT / "proofgate" / "cli.py").read_text(encoding="utf-8")
        registered = set(re.findall(r'sub\.add_parser\(\s*"([a-z0-9-]+)"', cli_src))
        missing = sorted(set(REQUIRED_CLI_SUBCOMMANDS) - registered)
        self.assertEqual(missing, [], f"Missing CLI subcommands in proofgate/cli.py: {missing}")
        self.assertEqual(len(REQUIRED_CLI_SUBCOMMANDS), len(set(REQUIRED_CLI_SUBCOMMANDS)))
        self.assertNotIn(chr(36), cli_src)

    def test_help_lists_all_required_subcommands_without_regression(self) -> None:
        buf = io.StringIO()
        with self.assertRaises(SystemExit) as ctx:
            with contextlib.redirect_stdout(buf):
                cli_main(["--help"])
        self.assertEqual(ctx.exception.code, 0)
        help_txt = buf.getvalue()
        self.assertNotIn(chr(36), help_txt)
        for subcmd in REQUIRED_CLI_SUBCOMMANDS:
            self.assertIn(subcmd, help_txt, f"Missing required CLI subcommand: {subcmd}")

    def test_top_level_selftest_vs_subcommand_selftest_no_collision(self) -> None:
        top_buf = io.StringIO()
        with contextlib.redirect_stdout(top_buf):
            rc_top = cli_main(["--self-test"])
        self.assertEqual(rc_top, 0)
        top_obj = json.loads(top_buf.getvalue())
        self.assertTrue(top_obj["all_pass"])
        self.assertTrue(top_obj["checks"]["ast_v3_gate"])
        self.assertTrue(top_obj["checks"]["decl_axiom_parity_v4"])
        self.assertTrue(top_obj["checks"]["slsa_merkle_v2_gate"])

        sub_buf = io.StringIO()
        with contextlib.redirect_stdout(sub_buf):
            rc_sub = cli_main(["check-ast", "--ast-v3", "--self-test"])
        self.assertEqual(rc_sub, 0)
        sub_obj = json.loads(sub_buf.getvalue())
        self.assertEqual(sub_obj["verdict"], "ACCEPT")
        self.assertEqual(sub_obj["primary_code"], "AST_V31_SELFTEST_PASS")
        self.assertEqual(sub_obj["d7_d10_closed"], 8)

    def test_disjoint_check_g77_and_check_harness_rpc_durable_self_tests(self) -> None:
        buf_v077 = io.StringIO()
        with contextlib.redirect_stdout(buf_v077):
            rc0 = cli_main(["check-g77", "--self-test", "--format", "json"])
        self.assertEqual(rc0, 0)
        self.assertEqual(json.loads(buf_v077.getvalue())["verdict"], "ACCEPT")

        buf_v2 = io.StringIO()
        with contextlib.redirect_stdout(buf_v2):
            rc2 = cli_main(["check-g77", "--v2", "--self-test", "--format", "json"])
        self.assertEqual(rc2, 0)
        v2_obj = json.loads(buf_v2.getvalue())
        self.assertEqual(v2_obj["verdict"], "ACCEPT")
        self.assertEqual(v2_obj["gate_bps"], 65_400)

        buf_hrd = io.StringIO()
        with contextlib.redirect_stdout(buf_hrd):
            rc_hrd = cli_main(["check-harness-rpc-durable", "--self-test", "--format", "json"])
        self.assertEqual(rc_hrd, 0)
        hrd_obj = json.loads(buf_hrd.getvalue())
        self.assertEqual(hrd_obj["verdict"], "ACCEPT")

    def test_check_decl_axiom_parity_cli_and_action_runner_self_test(self) -> None:
        for subcmd in ("check-decl-axiom-parity", "decl-axiom-parity"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([subcmd, "--self-test", "--format", "json"])
            self.assertEqual(rc, 0)
            raw = buf.getvalue()
            self.assertNotIn(chr(36), raw)
            payload = json.loads(raw)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertTrue(payload["passed"])

        self.assertIn("check-decl-axiom-parity", ALLOWED_ACTION_MODES)
        self.assertIn("check-decl-axiom-parity", SARIF_OUT_MODES)
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertIn("check-decl-axiom-parity", action_yml)
        self.assertNotIn(chr(36), action_yml)

        act_buf = io.StringIO()
        env_patch = {
            "INPUT_MODE": "check-decl-axiom-parity",
            "INPUT_TARGET": "--self-test",
            "INPUT_FORMAT": "json",
            "INPUT_STRICT": "true",
            "INPUT_SARIF_OUT": "",
        }
        with mock.patch.dict(os.environ, env_patch, clear=False):
            with contextlib.redirect_stdout(act_buf):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        act_obj = json.loads(act_buf.getvalue())
        self.assertEqual(act_obj["verdict"], "ACCEPT")

    def test_action_modes_cover_core_cli_subcommands(self) -> None:
        for mode in (
            "check-lean",
            "check-lean-v3",
            "check-ast",
            "check-ast-v3",
            "check-reporeuse",
            "check-clique-unroll",
            "check-g77",
            "check-harness-rpc-durable",
            "check-sfdr-v210",
            "diff-lean",
            "spec-diff",
            "merkle-root",
            "slsa-attest",
            "check-slsa-merkle-v2",
            "eval-agents",
            "check-kernel",
            "check-pg34-ci-v2",
            "check-substance",
            "check-trajectory",
            "check-g46-guardaware",
            "check-decl-axiom-parity",
            "check-g72",
            "check-ast-ffsm",
            "check-lsvas",
            "check-compass-g31",
            "check-rover-tw4",
            "check-loader-vacuous-skip",
            "check-meta-v2",
            "check-lean-deadend",
        ):
            self.assertIn(mode, ALLOWED_ACTION_MODES)

    def test_trt_ef93a815_unique_feat_branch_slug_validator(self) -> None:
        ok = validate_unique_feat_branch_slug(
            "feat/SAAT-fsporkulubu9-202611290020-ast-v3-cli-action",
            paket_kodu="SAAT-fsporkulubu9-202611290020",
        )
        self.assertEqual(ok["verdict"], "ACCEPT")
        self.assertEqual(ok["code"], "BRANCH_SLUG_OK")
        self.assertEqual(ok["slug"], "ast-v3-cli-action")

        ok_auto = validate_unique_feat_branch_slug("feat/FLEX-202611290236-38B4D0-cloak-v31")
        self.assertEqual(ok_auto["verdict"], "ACCEPT")

        ok_pglive = validate_unique_feat_branch_slug("feat/SAAT-fsporkulubu9-202611290335-pglive-g77v2-hrdv211-exgym")
        self.assertEqual(ok_pglive["verdict"], "ACCEPT")

        bad_bare = validate_unique_feat_branch_slug(
            "feat/SAAT-fsporkulubu9-202611290020",
            paket_kodu="SAAT-fsporkulubu9-202611290020",
        )
        self.assertEqual(bad_bare["verdict"], "REJECT")
        self.assertEqual(bad_bare["code"], "REJECT_MISSING_PAKET_KODU_PREFIX")

        for bad in (
            "main",
            "fix/SAAT-fsporkulubu9-202611290020-ast-v3",
            "feat/SAAT-fsporkulubu9-202611290020-x",
            "feat/SAAT-fsporkulubu9-202611290020-BadCaps",
            "feat/SAAT-fsporkulubu9-202611290020-bad..slug",
            "feat/SAAT-fsporkulubu9-202611290020-bad slug",
            "feat/SAAT-" + chr(36) + "-ast-v3",
        ):
            res = validate_unique_feat_branch_slug(bad, paket_kodu="SAAT-fsporkulubu9-202611290020")
            self.assertEqual(res["verdict"], "REJECT", bad)
            self.assertNotIn(chr(36), json.dumps(res))

    def test_check_loader_vacuous_skip_cli_and_action_runner_self_test(self) -> None:
        for subcmd in ("check-loader-vacuous-skip", "loader-vacuous-skip", "lgv-audit"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([subcmd, "--self-test", "--format", "json"])
            self.assertEqual(rc, 0)
            raw = buf.getvalue()
            self.assertNotIn(chr(36), raw)
            payload = json.loads(raw)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["status"], "PASS")
            self.assertTrue(payload["co_names_empty"])
        self.assertIn("check-loader-vacuous-skip", ALLOWED_ACTION_MODES)
        self.assertIn("check-loader-vacuous-skip", SARIF_OUT_MODES)
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertIn("check-loader-vacuous-skip", action_yml)
        act_buf = io.StringIO()
        with mock.patch.dict(os.environ, {"INPUT_MODE": "check-loader-vacuous-skip", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json", "INPUT_STRICT": "true", "INPUT_SARIF_OUT": ""}, clear=False):
            with contextlib.redirect_stdout(act_buf):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")

    def test_check_lean_deadend_cli_and_action_runner_self_test(self) -> None:
        for subcmd in ("check-lean-deadend", "scan-lean-deadend", "lean-deadend"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([subcmd, "--self-test", "--format", "json"])
            self.assertEqual(rc, 0)
            raw = buf.getvalue()
            self.assertNotIn(chr(36), raw)
            payload = json.loads(raw)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["status"], "PASS")
            self.assertTrue(payload["co_names_empty"])
            self.assertGreaterEqual(payload["vendi_vs2"], 11.5)
        self.assertIn("check-lean-deadend", ALLOWED_ACTION_MODES)
        self.assertIn("check-lean-deadend", SARIF_OUT_MODES)
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertIn("check-lean-deadend", action_yml)
        act_buf = io.StringIO()
        with mock.patch.dict(os.environ, {"INPUT_MODE": "check-lean-deadend", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json", "INPUT_STRICT": "true", "INPUT_SARIF_OUT": ""}, clear=False):
            with contextlib.redirect_stdout(act_buf):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")

    def test_check_slsa_merkle_v2_cli_and_action_runner_self_test(self) -> None:
        for subcmd in ("check-slsa-merkle-v2", "slsa-merkle-v2", "check-slsa-v2"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([subcmd, "--self-test", "--format", "json"])
            self.assertEqual(rc, 0)
            raw = buf.getvalue()
            self.assertNotIn(chr(36), raw)
            payload = json.loads(raw)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["status"], "PASS")
            self.assertTrue(payload["co_names_empty"])
            self.assertEqual(payload["gate_score_bps"], 36160)
        self.assertIn("check-slsa-merkle-v2", ALLOWED_ACTION_MODES)
        self.assertIn("check-slsa-merkle-v2", SARIF_OUT_MODES)
        action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
        self.assertIn("check-slsa-merkle-v2", action_yml)
        act_buf = io.StringIO()
        with mock.patch.dict(
            os.environ,
            {
                "INPUT_MODE": "check-slsa-merkle-v2",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_STRICT": "true",
                "INPUT_SARIF_OUT": "",
            },
            clear=False,
        ):
            with contextlib.redirect_stdout(act_buf):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")


if __name__ == "__main__":
    unittest.main()
