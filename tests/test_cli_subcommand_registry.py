"""Subcommand registry & unique branch-slug regression gate for proofgate/cli.py (TRT-EF93A815)."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import pathlib
import re
import unittest

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

REQUIRED_CORE_SUBCOMMANDS = frozenset({
    "check-lean",
    "check-ast",
    "diff-lean",
    "merkle-root",
    "slsa-attest",
    "eval-agents",
    "check-kernel",
    "check-substance",
    "check-trajectory",
    "check-g77",
    "check-harness-rpc-durable",
})

_UNIQUE_FEAT_BRANCH_RE = re.compile(r"^feat/[A-Za-z0-9][A-Za-z0-9._-]{5,}-[a-z0-9][a-z0-9-]{2,}\Z")


def validate_unique_feat_branch_slug(branch_name: str, existing_branches: set[str] | None = None) -> tuple[bool, str]:
    """Enforce TRT-EF93A815 `feat/<paket_kodu>-<slug>` unique branch naming."""
    if not isinstance(branch_name, str) or not branch_name.strip():
        return False, "REJECT_EMPTY_BRANCH"
    if chr(36) in branch_name:
        return False, "REJECT_CHR36_IN_BRANCH"
    if not _UNIQUE_FEAT_BRANCH_RE.match(branch_name):
        return False, "REJECT_MISSING_PAKET_OR_SLUG_FORMAT"
    tail = branch_name[len("feat/") :]
    if tail.count("-") < 2:
        return False, "REJECT_BARE_PAKET_WITHOUT_SLUG"
    if existing_branches and branch_name in existing_branches:
        return False, "REJECT_BRANCH_COLLISION"
    return True, "ACCEPT_UNIQUE_FEAT_BRANCH"


class TestCliSubcommandRegistry(unittest.TestCase):
    def test_required_subcommands_registered_in_cli(self) -> None:
        cli_src = (REPO_ROOT / "proofgate" / "cli.py").read_text(encoding="utf-8")
        registered = set(re.findall(r'sub\.add_parser\(\s*"([a-z0-9-]+)"', cli_src))
        missing = sorted(REQUIRED_CORE_SUBCOMMANDS - registered)
        self.assertEqual(missing, [], f"Missing CLI subcommands in proofgate/cli.py: {missing}")
        self.assertNotIn(chr(36), cli_src)

    def test_disjoint_check_g77_and_check_harness_rpc_durable_self_tests(self) -> None:
        buf_v077 = io.StringIO()
        with redirect_stdout(buf_v077):
            rc0 = main(["check-g77", "--self-test", "--format", "json"])
        self.assertEqual(rc0, 0)
        self.assertEqual(json.loads(buf_v077.getvalue())["verdict"], "ACCEPT")

        buf_v2 = io.StringIO()
        with redirect_stdout(buf_v2):
            rc2 = main(["check-g77", "--v2", "--self-test", "--format", "json"])
        self.assertEqual(rc2, 0)
        v2_obj = json.loads(buf_v2.getvalue())
        self.assertEqual(v2_obj["verdict"], "ACCEPT")
        self.assertEqual(v2_obj["gate_bps"], 65_400)

        buf_hrd = io.StringIO()
        with redirect_stdout(buf_hrd):
            rc_hrd = main(["check-harness-rpc-durable", "--self-test", "--format", "json"])
        self.assertEqual(rc_hrd, 0)
        hrd_obj = json.loads(buf_hrd.getvalue())
        self.assertEqual(hrd_obj["verdict"], "ACCEPT")

        buf_top = io.StringIO()
        with redirect_stdout(buf_top):
            rc_top = main(["--self-test"])
        self.assertEqual(rc_top, 0)
        self.assertTrue(json.loads(buf_top.getvalue())["all_pass"])

    def test_trt_ef93a815_unique_branch_slug_policy(self) -> None:
        existing = {"feat/SAAT-gugilokan7-202611282117", "feat/KOTA-K4-keremp309-202611281835"}
        ok, code = validate_unique_feat_branch_slug(
            "feat/SAAT-fsporkulubu9-202611290335-pglive-g77v2-hrdv211-exgym",
            existing,
        )
        self.assertTrue(ok, code)
        self.assertEqual(validate_unique_feat_branch_slug("main", existing)[0], False)
        self.assertEqual(validate_unique_feat_branch_slug("feat/SAAT-gugilokan7-202611282117", existing)[0], False)


if __name__ == "__main__":
    unittest.main()
