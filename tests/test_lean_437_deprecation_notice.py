"""Regression tests for Lean 4.37+ boundary & deprecation notices."""
from pathlib import Path

from proofgate.cli import build_cli_parser


REPO_ROOT = Path(__file__).resolve().parent.parent


def test_readme_documents_lean_437_boundary_and_t06_t09():
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    assert "lake check --paranoid" in readme
    assert "lake comparator --paranoid" in readme
    assert "docs/LEAN_437_BENCHMARK.md" in readme
    assert "@[implemented_by]" in readme
    assert "@[extern]" in readme
    assert "transitive `import`" in readme


def test_benchmark_doc_records_8_sinama_and_t06_t09():
    doc = (REPO_ROOT / "docs" / "LEAN_437_BENCHMARK.md").read_text(encoding="utf-8")
    for token in (
        "acik17305",
        "karakter",
        "saglam",
        "T01_clean",
        "T06_implemented_by",
        "T07_extern",
        "T08_set_option",
        "T09_vacuous",
        "lake comparator --paranoid",
    ):
        assert token in doc, f"Missing {token} in benchmark doc"


def test_cli_help_marks_kernel_diff_deprecated_and_check_lean_companion():
    parser = build_cli_parser()
    sub_actions = [a for a in parser._actions if getattr(a, "choices", None)]
    help_map = {}
    for action in sub_actions:
        for choice_action in getattr(action, "_choices_actions", []):
            help_map[choice_action.dest] = choice_action.help or ""
    assert "DEPRECATED" in help_map["check-kernel"]
    assert "lake check --paranoid" in help_map["check-kernel"]
    assert "DEPRECATED" in help_map["diff-lean"]
    assert "lake comparator --paranoid" in help_map["diff-lean"]
    assert "single-file source-policy pre-screen" in help_map["check-lean"]
    assert "no transitive imports" in help_map["check-lean"]
    assert "lake check --paranoid" in help_map["check-lean"]
