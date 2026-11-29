"""CLI Subcommand Registry & TRT-EF93A815 Branch-Slug Regression Gate."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import unittest

from proofgate.action_runner import ALLOWED_ACTION_MODES
from proofgate.cli import main as cli_main
from proofgate.cli import validate_unique_feat_branch_slug

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

REQUIRED_CLI_SUBCOMMANDS = (
    "check-lean",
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
    "eval-agents",
    "check-kernel",
    "check-pg34-ci-v2",
    "check-substance",
    "check-trajectory",
)


class TestCliSubcommandRegistry(unittest.TestCase):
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

        sub_buf = io.StringIO()
        with contextlib.redirect_stdout(sub_buf):
            rc_sub = cli_main(["check-ast", "--ast-v3", "--self-test"])
        self.assertEqual(rc_sub, 0)
        sub_obj = json.loads(sub_buf.getvalue())
        self.assertEqual(sub_obj["verdict"], "ACCEPT")
        self.assertEqual(sub_obj["primary_code"], "AST_V31_SELFTEST_PASS")
        self.assertEqual(sub_obj["d7_d10_closed"], 8)

    def test_action_modes_cover_core_cli_subcommands(self) -> None:
        for mode in (
            "check-lean",
            "check-ast",
            "check-ast-v3",
            "check-reporeuse",
    "check-clique-unroll",
            "check-g77",
            "check-sfdr-v210",
            "diff-lean",
            "spec-diff",
            "merkle-root",
            "slsa-attest",
            "eval-agents",
            "check-kernel",
    "check-pg34-ci-v2",
            "check-substance",
            "check-trajectory",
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

        # Reject bare paket_kodu branch without descriptive lowercase slug
        bad_bare = validate_unique_feat_branch_slug(
            "feat/SAAT-fsporkulubu9-202611290020",
            paket_kodu="SAAT-fsporkulubu9-202611290020",
        )
        self.assertEqual(bad_bare["verdict"], "REJECT")
        self.assertEqual(bad_bare["code"], "REJECT_MISSING_PAKET_KODU_PREFIX")

        # Reject wrong prefix, spaces, path traversal, uppercase slug, and chr(36)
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


if __name__ == "__main__":
    unittest.main()
