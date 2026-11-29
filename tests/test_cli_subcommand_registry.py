"""Subcommand registry regression gate for proofgate/cli.py (TRT-EF93A815)."""
from __future__ import annotations

import io
import json
import re
import pathlib
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

REQUIRED_SUBCOMMANDS = frozenset({
    "check-lean",
    "check-ast",
    "diff-lean",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "check-kernel",
    "check-substance",
    "check-trajectory",
    "check-decl-axiom-parity-v7",
})


class TestCliSubcommandRegistry(unittest.TestCase):
    def test_all_required_subcommands_registered_in_cli(self) -> None:
        cli_src = (REPO_ROOT / "proofgate" / "cli.py").read_text(encoding="utf-8")
        registered = set(re.findall(r'sub\.add_parser\(\s*"([a-z0-9-]+)"', cli_src))
        missing = sorted(REQUIRED_SUBCOMMANDS - registered)
        self.assertEqual(missing, [], f"Missing CLI subcommands: {missing}")

    def test_top_level_and_subcommand_self_test_do_not_collide(self) -> None:
        buf_top = io.StringIO()
        with redirect_stdout(buf_top):
            rc_top = main(["--self-test"])
        self.assertEqual(rc_top, 0)
        self.assertTrue(json.loads(buf_top.getvalue())["all_pass"])

        buf_sub = io.StringIO()
        with redirect_stdout(buf_sub):
            rc_sub = main(["check-decl-axiom-parity-v7", "--self-test"])
        self.assertEqual(rc_sub, 0)
        sub_data = json.loads(buf_sub.getvalue())
        self.assertEqual(sub_data["verdict"], "ACCEPT")
        self.assertIn("self_test", sub_data)


if __name__ == "__main__":
    unittest.main()
