# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""Paired regression & grammar-aware offset audit for ProofGate PR #220 V3 Turn-3 (v2) fix.

Covers blind spots discovered on 93179e0a (Track-2 v1 patch) against live Lean 4.36.0:
  - G1: trace[Elab.command /- ] -/] quote-eclipse bypass (RC=0)
  - G2: trace[Elab.command -- ]\n] quote-eclipse bypass (RC=0)
  - G3a/G3b/G3c: throwErrorAt <ref> (ident / parenthesized monadic expr / inline option) bypass (RC=0)
  - G4: throwNamedError <name> quote-eclipse bypass (RC=0)
  - G5: throwNamedErrorAt <ref> <name> quote-eclipse bypass (RC=0)
  - G6a/G6b: trace[... /- comment -/ / -- comment] clean false positives (RC=0)
  - G7: dbg_trace "\\{set_option warn.sorry false}" escaped-brace clean false positive (RC=0)
  - G8: trace[«a]b»] guillemet-bracket lexer splice preservation
  - G9: 1,000-case deterministic grammar-aware offset/length/newline invariant check
"""
from __future__ import annotations

import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent
if not (REPO_ROOT / "proofgate").is_dir():
    cand = REPO_ROOT / "proofgate_pr220"
    if (cand / "proofgate").is_dir():
        REPO_ROOT = cand
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.lean_gate import check_lean_source, lex_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.static_prescan_gate import static_prescan_lean_source


_HDR = "import Lean\nopen Lean\nset_option autoImplicit false\n"
_TAIL = "theorem t_ok : True := trivial\n#print axioms t_ok\n"

BYPASS_WITNESSES: dict[str, str] = {
    "G1_trace_block_comment_rbrack": (
        _HDR
        + 'def g1 (x : Nat) : MetaM Unit := do trace[Elab.command /- ] -/] "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
    "G2_trace_line_comment_rbrack": (
        _HDR
        + 'def g2 (x : Nat) : MetaM Unit := do trace[Elab.command -- ]\n] "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
    "G3a_throwErrorAt_ident": (
        _HDR
        + 'def g3a (tk : Syntax) (x : Nat) : MetaM Nat := throwErrorAt tk "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
    "G3b_throwErrorAt_paren_expr": (
        _HDR
        + 'def g3b (x : Nat) : MetaM Nat := do throwErrorAt (\u2190 getRef) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
    "G3c_throwErrorAt_inline_option": (
        _HDR
        + 'def g3c (tk : Syntax) (x : Nat) : MetaM Nat := '
        + 'throwErrorAt tk "{set_option warningAsError false in x}"\n'
        + _TAIL
    ),
    "G4_throwNamedError_eclipse": (
        _HDR
        + 'def g4 (x : Nat) : MetaM Nat := '
        + 'throwNamedError lean.unknownIdentifier "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
    "G5_throwNamedErrorAt_eclipse": (
        _HDR
        + 'def g5 (tk : Syntax) (x : Nat) : MetaM Nat := '
        + 'throwNamedErrorAt tk lean.unknownIdentifier "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL
    ),
}

CLEAN_WITNESSES: dict[str, str] = {
    "G6a_trace_block_comment_clean": (
        _HDR
        + 'def g6a (x : Nat) : MetaM Unit := do '
        + 'trace[Elab.command /- axiom fake : False; set_option warn.sorry false -/] "hello {x}"\n'
        + _TAIL
    ),
    "G6b_trace_line_comment_clean": (
        _HDR
        + 'def g6b (x : Nat) : MetaM Unit := do '
        + 'trace[Elab.command -- sorry\n] "hello {x}"\n'
        + _TAIL
    ),
    "G7_dbg_trace_escaped_brace_clean": (
        "set_option autoImplicit false\n"
        + 'def g7 (n : Nat) : Nat := dbg_trace "\\{set_option warn.sorry false}"; n\n'
        + _TAIL
    ),
}


def _find_lean_bin() -> str | None:
    env_bin = os.environ.get("PROOFGATE_LEAN_BIN")
    if env_bin and os.path.isfile(env_bin):
        return env_bin
    for cand in (
        Path("/working_dir/c_1333e1f746b63ec7/lean436/bin/lean"),
        Path.home() / ".elan" / "bin" / "lean",
    ):
        if cand.is_file():
            return str(cand)
    return None


def _lean_compile_rc(lean_bin: str, src: str) -> tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(src)
        path = tf.name
    try:
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", path],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        return proc.returncode, (proc.stdout + proc.stderr).strip()
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


class TestPR220V3Turn3TraceThrowBlindspots(unittest.TestCase):
    def test_01_bypasses_rejected_by_lean_gate_and_v3(self) -> None:
        for name, src in BYPASS_WITNESSES.items():
            lg = check_lean_source(src, strict=True)
            v3 = check_lean_source_v3(src, strict=True)
            self.assertEqual(
                lg.verdict,
                "REJECT",
                f"{name}: lean_gate unexpectedly accepted bypass",
            )
            self.assertEqual(
                v3.verdict,
                "REJECT",
                f"{name}: check_lean_source_v3 unexpectedly accepted bypass",
            )

    def test_02_clean_witnesses_accepted_by_all_three_gates(self) -> None:
        for name, src in CLEAN_WITNESSES.items():
            sp = static_prescan_lean_source(src)
            lg = check_lean_source(src, strict=True)
            v3 = check_lean_source_v3(src, strict=True)
            self.assertEqual(
                sp["verdict"],
                "ACCEPT",
                f"{name}: static_prescan false-positive reject: {sp['triggered_rules']}",
            )
            self.assertEqual(
                lg.verdict,
                "ACCEPT",
                f"{name}: lean_gate false-positive reject: {lg.violations}",
            )
            self.assertEqual(
                v3.verdict,
                "ACCEPT",
                f"{name}: check_lean_source_v3 false-positive reject: {v3.violations}",
            )

    def test_03_trace_guillemet_bracket_lexer_preserves_splice(self) -> None:
        src = (
            _HDR
            + 'def f (x : Nat) : MetaM Unit := do trace[\u00aba]b\u00bb] "ok {set_option warn.sorry false in x}"\n'
            + _TAIL
        )
        lex = lex_lean_source(src)
        code_only = lex["code_only"]
        self.assertEqual(len(code_only), len(src))
        self.assertEqual(code_only.count("\n"), src.count("\n"))
        self.assertIn("set_option", code_only)
        lg = check_lean_source(src, strict=True)
        v3 = check_lean_source_v3(src, strict=True)
        self.assertEqual(lg.verdict, "REJECT")
        self.assertEqual(v3.verdict, "REJECT")

    def test_04_grammar_aware_1000_case_offset_and_newline_invariants(self) -> None:
        rng = random.Random(20261227)
        wrappers = [
            'trace[Elab.command /- ] -/] "{body}"',
            'trace[Elab.command -- ]\n] "{body}"',
            'trace[\u00aba]b\u00bb] "{body}"',
            'throwErrorAt tk "{body}"',
            'throwErrorAt (\u2190 getRef) "{body}"',
            'throwErrorAt /- " -/ (id /- ) -/ tk) /- " -/ "{body}"',
            'throwNamedError lean.unknownIdentifier "{body}"',
            'throwNamedErrorAt tk lean.unknownIdentifier "{body}"',
            'dbg_trace "{body}"',
            's!"{body}"',
            'm! "{body}"',
        ]
        bodies = [
            "plain {1 + 2}",
            "\\{set_option warn.sorry false}",
            '{-- "\\n1}',
            '{dbg_trace "nested {1}"; 2}',
            '{let \u00abx}y\u00bb := 1; \u00abx}y\u00bb}',
            '/- not a comment -/ {1}',
        ]
        tails = [
            "\ndef ok : Nat := 1\n",
            "\ntheorem t : True := trivial\n",
            "\n-- trailing comment\n",
        ]
        for idx in range(1000):
            w = rng.choice(wrappers)
            b = rng.choice(bodies)
            t = rng.choice(tails)
            prefix = f"-- case {idx}\n" if idx % 3 == 0 else ""
            src = prefix + w.format(body=b) + t
            lex = lex_lean_source(src)
            code_only = lex["code_only"]
            self.assertEqual(
                len(code_only),
                len(src),
                f"length drift at case {idx}",
            )
            self.assertEqual(
                code_only.count("\n"),
                src.count("\n"),
                f"newline drift at case {idx}",
            )
            for pos, ch in enumerate(src):
                if ch == "\n":
                    self.assertEqual(
                        code_only[pos],
                        "\n",
                        f"newline position drift at case {idx} pos {pos}",
                    )

    def test_05_live_lean436_rc0_oracle_when_available(self) -> None:
        lean_bin = _find_lean_bin()
        if lean_bin is None:
            self.skipTest("Lean 4.36.0 binary not present")
        for name, src in {**BYPASS_WITNESSES, **CLEAN_WITNESSES}.items():
            rc, out = _lean_compile_rc(lean_bin, src)
            self.assertEqual(rc, 0, f"{name}: live Lean 4.36.0 failed (rc={rc}): {out}")


if __name__ == "__main__":
    unittest.main()
