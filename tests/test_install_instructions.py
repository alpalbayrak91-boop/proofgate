# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""The `proofgate` name on PyPI belongs to an unrelated project.

Any text in this repository that tells a reader to `pip install proofgate` without pointing at this repository would make
them install someone else's code, so every such instruction must carry an explicit source.
"""
from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUFFIXES = {".md", ".py", ".toml", ".yml", ".yaml", ".txt", ".ipynb", ".json", ".sh"}
SKIP_DIRS = {".git", "node_modules", "__pycache__", ".venv"}
INSTALL = re.compile(r"(?:pip3?|pipx|uv pip|uv tool)\s+install\s+(?:-\S+\s+)*[\"'\\]*proofgate\b(?P<rest>[^\n`]*)", re.IGNORECASE)


def unsourced_installs(text: str) -> list[str]:
    """Install commands that would resolve `proofgate` on PyPI instead of in this repository."""
    return [m.group(0).strip() for m in INSTALL.finditer(text) if "git+https://github.com/alpalbayrak91-boop/proofgate" not in m.group("rest")]


class TestInstallInstructions(unittest.TestCase):
    def test_detector_flags_pypi_installs_only(self) -> None:
        for bad in ("pip install proofgate", "pip install proofgate[mcp]", "pip3 install -U 'proofgate'", "pipx install proofgate==2.9.0"):
            self.assertEqual(len(unsourced_installs(bad)), 1, bad)
        for good in (
            'pip install "proofgate @ git+https://github.com/alpalbayrak91-boop/proofgate"',
            'pip install "proofgate[mcp] @ git+https://github.com/alpalbayrak91-boop/proofgate"',
            "python3 -m pip install -e '.[dev,mcp]'",
        ):
            self.assertEqual(unsourced_installs(good), [], good)

    def test_repository_never_points_readers_at_the_pypi_package(self) -> None:
        found = []
        for path in ROOT.rglob("*"):
            if path.suffix not in SUFFIXES or path == Path(__file__).resolve() or SKIP_DIRS & set(path.parts) or not path.is_file():
                continue
            for number, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
                if unsourced_installs(line) and "installs someone else's code" not in line:
                    found.append(f"{path.relative_to(ROOT)}:{number}: {line.strip()[:120]}")
        self.assertEqual(found, [])


if __name__ == "__main__":
    unittest.main()
