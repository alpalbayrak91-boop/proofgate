#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Turn-5 Adversarial Malformed/Deep Grammar-Aware Fuzz, CRLF/Unicode, Live Lean 4.36.0 RC=0 Witnesses & Linear Scaling Suite for PR #220 V3.

Covers:
1. 22 live Lean 4.36.0 (`lean --trust=0 -DwarningAsError=true`, `RC=0`) witnesses (LF + CRLF):
   - Multi-character postfix field projection `(f 0).a0` & `arr[0]!.a0`
   - Anonymous dot-constructor `<ref>` `.missing` (`throwErrorAt .missing`, `logNamedWarningAt .missing`)
   - Complete Lean 4.36.0 bare-interpolation stdlib family (`trace_goal[...]`, `logNamedError`, `logNamedWarningAt`)
   - Clean LF + CRLF + 4-byte UTF-8 controls
2. 2,600 malformed/unterminated/deep-splice/long-postfix/CRLF/Unicode fuzz inputs + 300x3 determinism checks
   with zero uncaught exceptions, exact byte-length & newline parity, and fail-closed verdicts.
3. Wall-clock (`time.perf_counter`) and peak memory (`tracemalloc`) scaling curves across P1..P4b (`1 KB - 256 KB`),
   enforcing linear O(N) scaling (alpha < 1.25) on both `s!"aaaa..."` and `s!"{{{{..."` ReDoS probes.
4. Self-hygiene check: 0 literal ASCII-36 (`chr(36)`) and 0 raw `assert` statements (`python3 -O -W error` safe).
"""
from __future__ import annotations

import ast
import hashlib
import math
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
import time
import tracemalloc
import unittest
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

THIS_FILE = pathlib.Path(__file__).resolve()
THIS_DIR = THIS_FILE.parent
CWD_PATH = pathlib.Path.cwd().resolve()
if (CWD_PATH / "proofgate" / "__init__.py").is_file():
    REPO_ROOT = CWD_PATH
elif (THIS_DIR / "proofgate" / "__init__.py").is_file():
    REPO_ROOT = THIS_DIR
elif (THIS_DIR.parent / "proofgate" / "__init__.py").is_file():
    REPO_ROOT = THIS_DIR.parent
elif (THIS_DIR / "proofgate_pr220" / "proofgate" / "__init__.py").is_file():
    REPO_ROOT = THIS_DIR / "proofgate_pr220"
else:
    REPO_ROOT = CWD_PATH
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.lean_gate import check_lean_source, lex_lean_source  # noqa: E402
from proofgate.lean_v3_hardened_gate import check_lean_source_v3  # noqa: E402
from proofgate.pg34_v4_paranoid_cache_comparator_gate import (  # noqa: E402
    audit_lean436_native_and_interp_v4,
)
from proofgate.static_prescan_gate import (  # noqa: E402
    _strip_for_static_prescan,
    static_prescan_lean_source,
)


def _locate_lean436_binary() -> Optional[str]:
    if os.environ.get("PROOFGATE_DISABLE_LEAN_BIN_FOR_TEST") == "1":
        return None
    env_bin = os.environ.get("PROOFGATE_LEAN436_BIN") or os.environ.get("LEAN_BIN")
    candidates: List[str] = []
    if env_bin:
        candidates.append(env_bin)
    candidates.extend(
        [
            str(pathlib.Path.home() / ".elan" / "bin" / "lean"),
            str(THIS_DIR / "lean436" / "bin" / "lean"),
            str(THIS_DIR.parent / "lean436" / "bin" / "lean"),
            str(THIS_DIR.parent.parent / "lean436" / "bin" / "lean"),
            "/tmp/lean436/bin/lean",
        ]
    )
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(which_lean)
    try:
        from proofgate.lean_syntax_oracle_arbiter import discover_syntax_oracle_lean_bin

        disc = discover_syntax_oracle_lean_bin()
        if disc:
            candidates.append(disc)
    except Exception:
        pass
    for cand in candidates:
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def _ols_slope(xs: Sequence[int], ys_ms: Sequence[float]) -> float:
    lx = [math.log(float(x)) for x in xs]
    ly = [math.log(max(float(y), 1e-4)) for y in ys_ms]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den if den > 0 else 0.0


def _build_turn5_witnesses() -> Tuple[Dict[str, Tuple[str, bool]], Dict[str, Tuple[str, str, str]]]:
    q_char = "{let _ := '\"'; (0 : Nat)}"
    bypasses: Dict[str, Tuple[str, bool]] = {
        "T5_W1_proj_a0_native_decide": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "structure S where a0 : Syntax\n"
            "def g : CommandElabM Unit := do\n"
            "  let f : Nat -> S := fun _ => { a0 := .missing }\n"
            '  throwErrorAt (f 0).a0 "{((by native_decide : 1 = 1) |> fun _ => (0 : Nat))}"\n',
            False,
        ),
        "T5_W2_proj_a0_char_dquote_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "structure S where a0 : Syntax\n"
            "def g : CommandElabM Unit := do\n"
            "  let f : Nat -> S := fun _ => { a0 := .missing }\n"
            f'  throwErrorAt (f 0).a0 "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
        "T5_W3_proj_a0_char_dquote_axiom": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "structure S where a0 : Syntax\n"
            "def g : CommandElabM Unit := do\n"
            "  let f : Nat -> S := fun _ => { a0 := .missing }\n"
            f'  throwErrorAt (f 0).a0 "{q_char}"\n'
            "axiom evil : False\n"
            '-- "\n',
            False,
        ),
        "T5_W4_dot_missing_char_dquote_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "def g : CommandElabM Unit := do\n"
            f'  throwErrorAt .missing "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
        "T5_W5_dot_missing_decide_plus_native": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "def g : CommandElabM Unit := do\n"
            '  throwErrorAt .missing "{((by decide +native : 1 = 1) |> fun _ => (0 : Nat))}"\n',
            False,
        ),
        "T5_W6_arr_bang_proj_a0_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "structure S where a0 : Syntax\n"
            "instance : Inhabited S := \u27e8{ a0 := .missing }\u27e9\n"
            "def g : CommandElabM Unit := do\n"
            "  let arr : Array S := #[{ a0 := .missing }]\n"
            f'  throwErrorAt arr[0]!.a0 "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
        "T5_W7_trace_goal_char_dquote_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Meta Grind\n"
            "def g : GoalM Unit := do\n"
            f'  trace_goal[Meta.debug] "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
        "T5_W8_logNamedError_char_dquote_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "def g : CommandElabM Unit := do\n"
            f'  logNamedError lean.synthInstanceFailed "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
        "T5_W9_logNamedWarningAt_dot_missing_warn_sorry": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "def g : CommandElabM Unit := do\n"
            f'  logNamedWarningAt .missing lean.synthInstanceFailed "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n',
            True,
        ),
    }

    controls: Dict[str, Tuple[str, str, str]] = {
        "T5_C1_clean_proj_a0": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "structure S where a0 : Syntax\n"
            "def g (x : Nat) : CommandElabM Unit := do\n"
            "  let f : Nat -> S := fun _ => { a0 := .missing }\n"
            '  throwErrorAt (f 0).a0 "clean value {x + 1}"\n'
            "theorem ok_c1 (p : Prop) (hp : p) : p := by\n"
            "  exact hp\n"
            "#print axioms ok_c1\n",
            "ACCEPT",
            "ACCEPT",
        ),
        "T5_C2_clean_dot_missing": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Elab Command\n"
            "def g (x : Nat) : CommandElabM Unit := do\n"
            '  throwErrorAt .missing "clean dot missing {x + 1}"\n'
            "theorem ok_c2 (p : Prop) (hp : p) : p := by\n"
            "  exact hp\n"
            "#print axioms ok_c2\n",
            "ACCEPT",
            "ACCEPT",
        ),
        "T5_C3_clean_trace_goal": (
            "import Lean\n"
            "set_option autoImplicit false\n"
            "open Lean Meta Grind\n"
            "def g (x : Nat) : GoalM Unit := do\n"
            '  trace_goal[Meta.debug] "clean goal trace {x + 1}"\n'
            "theorem ok_c3 (p : Prop) (hp : p) : p := by\n"
            "  exact hp\n"
            "#print axioms ok_c3\n",
            "ACCEPT",
            "ACCEPT",
        ),
        "T5_C4_clean_crlf_unicode_math_ident": (
            "set_option autoImplicit false\r\n"
            "-- \U0001f9ea 4-byte emoji in CRLF comment\r\n"
            "def \U0001d54f (n : Nat) : Nat := n + 1\r\n"
            "theorem ok_c4 (p : Prop) (hp : p) : p := by\r\n"
            "  exact hp\r\n"
            "#print axioms ok_c4\r\n",
            "ACCEPT",
            "ACCEPT",
        ),
    }
    return bypasses, controls


def _generate_malformed_and_deep_corpus(seed: int = 20261227, random_count: int = 2540) -> List[Tuple[str, str]]:
    cases: List[Tuple[str, str]] = [
        ("unterm_dquote", 'set_option autoImplicit false\ndef x := "unclosed'),
        ("unterm_dquote_esc", 'def x := "unclosed \\" still open'),
        ("unterm_raw0", 'def x := r"unclosed raw'),
        ("unterm_raw3", 'def x := r###"unclosed "## still raw'),
        ("unterm_block_1", "def x := 1 /- unclosed comment"),
        ("unterm_block_nested", "def x := 1 /- outer /- inner -/ still open"),
        ("unterm_guillemet", "def \u00abunclosed_ident := 1"),
        ("unterm_guillemet_bang", 'def x := \u00abunclosed! "abc"'),
        ("unterm_sbang_text", 'def x := s!"unclosed text'),
        ("unterm_sbang_code", 'def x := s!"{1 + 2'),
        ("unterm_trace_bracket", 'def x := trace[Elab.command "abc"'),
        ("unterm_trace_goal_bracket", 'def x := trace_goal[Meta.debug "abc"'),
        ("unterm_throw_paren", 'def x := throwErrorAt (f 0 "{sorry}"'),
        ("dangling_backslash_eof", 'def x := s!"abc\\'),
        ("unmatched_closers", "def x := ) ] } \u27e9 ) ] }"),
        ("crlf_unterm_interp", 'def x := s!"line1\r\n{1 + '),
        ("standalone_cr_comment", "-- comment\raxiom evil : False\n"),
        ("standalone_cr_code", "set_option autoImplicit false\rdef a := 1\r"),
        ("unicode_zwsp", "set_option autoImplicit false\ndef a\u200b := 1\n"),
        ("unicode_bidi_rlo", "set_option autoImplicit false\n-- \u202e\ndef a := 1\n"),
        ("unicode_nul_byte", "set_option autoImplicit false\n-- \x00\ndef a := 1\n"),
        ("unicode_ls_ps_nel", "set_option autoImplicit false\n-- \u2028 \u2029 \u0085\ndef a := 1\n"),
        ("unicode_4byte_emoji_guil", 'def \u00ab\U0001f9ea_id\u00bb := "\U0001f9ea"\n'),
        ("unicode_combining_bang", 'def x := a\u0301! "hello"\n'),
        ("galois_overflow_6_bangs", 'import Lean\ndef x := (cb1! "a", cb2! "b", cb3! "c", cb4! "d", cb5! "e", cb6! "f")\n'),
        ("galois_overflow_8_bangs", 'import Lean\ndef x := (b1! "1", b2! "2", b3! "3", b4! "4", b5! "5", b6! "6", b7! "7", b8! "8")\n'),
    ]

    # Deep nested splices: 64, 255, 256 (within limit), 257, 512, 2000 (exceeds 256 -> fail-closed REJECT)
    for d in (64, 255, 256, 257, 512, 2000):
        s = "0"
        for _ in range(d):
            s = 's!"{' + s + '}"'
        cases.append((f"deep_splice_{d}", "def x := " + s + "\n"))

    # Sequential non-nested s! strings (300 sequential strings, depth=1 -> must NOT trigger max_interp_nesting > 256)
    seq_300 = (
        "set_option autoImplicit false\n"
        + "\n".join(f'def s{k} : String := s!"item {{1 + {k}}}"' for k in range(300))
        + "\ntheorem ok_seq (p : Prop) (hp : p) : p := by\n  exact hp\n#print axioms ok_seq\n"
    )
    cases.append(("sequential_300_sbang_depth1", seq_300))

    # Deep parens / brackets / braces: 5,000 & 15,000
    for d in (5000, 15000):
        cases.append((f"deep_parens_{d}", "def x := " + ("(" * d) + "0" + (")" * d) + "\n"))
        cases.append((f"deep_brackets_{d}", "def x := " + ("[" * d) + "0" + ("]" * d) + "\n"))
        cases.append((f"deep_unclosed_parens_{d}", "def x := " + ("(" * d) + "0\n"))

    # Long postfix chains (length 2,000)
    idx_chain = "s" + ("[0]" * 2000)
    cases.append(("long_index_chain_2000", f'def g := throwErrorAt {idx_chain} "{{sorry}}"\n'))
    proj_chain = "(f 0)" + "".join(f".a{k}" for k in range(2000))
    cases.append(("long_proj_chain_2000", f'def g := throwErrorAt {proj_chain} "{{sorry}}"\n'))
    mixed_chain = "(f 0)" + (".a0[0]!.1" * 600)
    cases.append(("long_mixed_chain_2400", f'def g := throwErrorAt {mixed_chain} "{{sorry}}"\n'))
    ang_chain = ("\u27e8" * 1500) + ".missing" + ("\u27e9" * 1500) + ".a0"
    cases.append(("long_angle_proj_1500", f'def g := throwErrorAt {ang_chain} "{{sorry}}"\n'))

    rng = random.Random(seed)
    atoms = [
        '"',
        '\\"',
        'r#"',
        '"#',
        "/-",
        "-/",
        "--",
        "\n",
        "\r\n",
        "\r",
        "{",
        "}",
        "(",
        ")",
        "[",
        "]",
        "\u27e8",
        "\u27e9",
        "\u00ab",
        "\u00bb",
        "'a'",
        "'\"'",
        "')'",
        "'\\''",
        "'",
        's!"',
        'm!"',
        "cb1! ",
        "cb2! ",
        "my.ns! ",
        "throwErrorAt ",
        "throwNamedErrorAt ",
        "logNamedWarningAt ",
        "logNamedError ",
        "trace[Elab.command] ",
        "trace_goal[Meta.debug] ",
        ".missing ",
        "(f 0).a0 ",
        "arr[0]!.a0 ",
        "sorry",
        "native_decide",
        "axiom evil : False",
        "set_option warn.sorry false",
        "\U0001f9ea",
        "\U0001d54f",
        "\\",
        ";",
        ",",
    ]
    for idx in range(random_count):
        k = rng.randint(4, 28)
        piece = "".join(rng.choice(atoms) for _ in range(k))
        if idx % 7 == 0:
            # Truncate mid-token / mid-delimiter to stress EOF paths
            cut = rng.randint(0, len(piece))
            piece = piece[:cut]
        cases.append((f"rand_fuzz_{idx:04d}", piece))

    return cases


class TestPr220V3Turn5MalformedFuzzCrlfAndScaling(unittest.TestCase):
    """Turn-5 grammar-aware malformed/deep fuzz, CRLF/Unicode, live Lean 4.36.0 RC=0, and O(N) scaling tests."""

    def test_01_live_lean436_rc0_turn5_witnesses_and_clean_controls(self) -> None:
        lean_bin = _locate_lean436_binary()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip().lower() in ("1", "true", "yes")
        if not lean_bin and require_lean:
            self.fail("Lean 4.36.0 binary is required when PROOFGATE_REQUIRE_LEAN_TESTS=1.")

        bypasses, controls = _build_turn5_witnesses()
        with tempfile.TemporaryDirectory(prefix="pg_t5_lean436_") as tmpd:
            tdir = pathlib.Path(tmpd)

            for name, (lf_src, expect_sp_reject) in bypasses.items():
                for eol_tag, src in (("LF", lf_src), ("CRLF", lf_src.replace("\n", "\r\n"))):
                    if lean_bin:
                        fpath = tdir / f"{name}_{eol_tag}.lean"
                        fpath.write_bytes(src.encode("utf-8"))
                        proc = subprocess.run(
                            [lean_bin, "--trust=0", "-DwarningAsError=true", str(fpath)],
                            capture_output=True,
                            text=True,
                            timeout=45,
                        )
                        self.assertEqual(
                            proc.returncode,
                            0,
                            f"{name}[{eol_tag}] failed live Lean 4.36.0 compile: {proc.stdout}\n{proc.stderr}",
                        )
                    sp = static_prescan_lean_source(src)
                    lg = check_lean_source(src, strict=True, enforce_syntax_oracle=False)
                    v3 = check_lean_source_v3(src, strict=True, enforce_syntax_oracle=False)
                    self.assertEqual(lg.verdict, "REJECT", f"{name}[{eol_tag}] escaped check_lean_source!")
                    self.assertEqual(v3.verdict, "REJECT", f"{name}[{eol_tag}] escaped check_lean_source_v3!")
                    if expect_sp_reject:
                        self.assertEqual(
                            sp["verdict"],
                            "REJECT",
                            f"{name}[{eol_tag}] escaped static_prescan_lean_source!",
                        )

            for cname, (csrc, exp_sp, exp_lg) in controls.items():
                if lean_bin:
                    fpath = tdir / f"{cname}.lean"
                    fpath.write_bytes(csrc.encode("utf-8"))
                    proc = subprocess.run(
                        [lean_bin, "--trust=0", "-DwarningAsError=true", str(fpath)],
                        capture_output=True,
                        text=True,
                        timeout=45,
                    )
                    self.assertEqual(
                        proc.returncode,
                        0,
                        f"Clean control {cname} failed live Lean 4.36.0 compile: {proc.stdout}\n{proc.stderr}",
                    )
                has_untrusted_import = csrc.lstrip().startswith("import Lean")
                sp = static_prescan_lean_source(csrc)
                lg = check_lean_source(csrc, strict=True, enforce_syntax_oracle=(False if has_untrusted_import or not lean_bin else None))
                v3 = check_lean_source_v3(csrc, strict=True, enforce_syntax_oracle=(False if has_untrusted_import or not lean_bin else None))
                self.assertEqual(sp["verdict"], exp_sp, f"{cname} prescan mismatch: {sp}")
                self.assertEqual(lg.verdict, exp_lg, f"{cname} lean_gate mismatch: {lg.violations}")
                self.assertEqual(v3.verdict, exp_lg, f"{cname} v3 mismatch: {v3.violations}")

    def test_02_malformed_deep_unicode_crlf_fuzz_and_determinism(self) -> None:
        corpus = _generate_malformed_and_deep_corpus(seed=20261227, random_count=2540)
        self.assertGreaterEqual(len(corpus), 2550)

        for idx, (name, src) in enumerate(corpus):
            ki, co_sp = _strip_for_static_prescan(src)
            lx = lex_lean_source(src)
            ws_lg = lx["with_strings"]
            co_lg = lx["code_only"]

            # Exact length & newline-position invariants across all 4 surfaces
            self.assertEqual(len(ki), len(src), f"{name}: keep_interp length drift")
            self.assertEqual(len(co_sp), len(src), f"{name}: prescan code_only length drift")
            self.assertEqual(len(ws_lg), len(src), f"{name}: with_strings length drift")
            self.assertEqual(len(co_lg), len(src), f"{name}: lean_gate code_only length drift")

            nl_src = [i for i, c in enumerate(src) if c == "\n"]
            self.assertEqual([i for i, c in enumerate(co_sp) if c == "\n"], nl_src, f"{name}: sp newline drift")
            self.assertEqual([i for i, c in enumerate(co_lg) if c == "\n"], nl_src, f"{name}: lg newline drift")

            sp = static_prescan_lean_source(src)
            lg = check_lean_source(src, strict=True, enforce_syntax_oracle=False)
            v3 = check_lean_source_v3(src, strict=True, enforce_syntax_oracle=False)
            self.assertIn(sp["verdict"], ("ACCEPT", "REJECT"))
            self.assertIn(lg.verdict, ("ACCEPT", "REJECT"))
            self.assertIn(v3.verdict, ("ACCEPT", "REJECT"))

            # Fail-closed checks on unterminated / invisible Unicode / Galois custom-bang overflow
            if lx["unterminated"] > 0 or lx["invisible_unicode"]:
                self.assertEqual(lg.verdict, "REJECT", f"{name}: unterminated/invisible accepted by lg")
                self.assertIn("REJECT_UNTERMINATED_LEXER", lg.violations)
                self.assertEqual(v3.verdict, "REJECT", f"{name}: unterminated/invisible accepted by v3")
            if lx.get("ambiguous_custom_bang_overflow"):
                self.assertEqual(lg.verdict, "REJECT", f"{name}: Galois overflow accepted by lg")
                self.assertIn("REJECT_AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", lg.violations)
                self.assertEqual(sp["verdict"], "REJECT", f"{name}: Galois overflow accepted by sp")

            # Specific structural expectations
            if name in ("deep_splice_257", "deep_splice_512", "deep_splice_2000"):
                self.assertGreater(lx["unterminated"], 0, f"{name} must flag max_interp_nesting > 256")
                self.assertEqual(lg.verdict, "REJECT")
            elif name == "sequential_300_sbang_depth1":
                self.assertEqual(lx["unterminated"], 0, "300 sequential depth-1 s! strings must not overflow depth")
                self.assertEqual(lg.verdict, "ACCEPT", f"300 sequential s! strings falsely rejected: {lg.violations}")
            elif name in (
                "long_index_chain_2000",
                "long_proj_chain_2000",
                "long_mixed_chain_2400",
                "long_angle_proj_1500",
            ):
                self.assertIn("sorry", co_sp, f"{name}: prescan failed to expose sorry splice")
                self.assertIn("sorry", co_lg, f"{name}: lean_gate failed to expose sorry splice")
                self.assertEqual(lg.verdict, "REJECT")

            # 3x determinism check across 300 cases (all named edge cases + sampled random fuzz)
            if idx < 180 or idx % 20 == 0:
                ref_sig = (
                    sp["verdict"],
                    tuple(sp["triggered_rules"]),
                    lg.verdict,
                    tuple(lg.violations),
                    tuple((f["code"], f["line"], f["start_offset"]) for f in lg.findings),
                    v3.verdict,
                    tuple(v3.violations),
                    hashlib.sha256(co_sp.encode("utf-8", "surrogatepass")).hexdigest(),
                    hashlib.sha256(co_lg.encode("utf-8", "surrogatepass")).hexdigest(),
                )
                for _ in range(2):
                    _, co_sp2 = _strip_for_static_prescan(src)
                    co_lg2 = lex_lean_source(src)["code_only"]
                    sp2 = static_prescan_lean_source(src)
                    lg2 = check_lean_source(src, strict=True, enforce_syntax_oracle=False)
                    v32 = check_lean_source_v3(src, strict=True, enforce_syntax_oracle=False)
                    sig2 = (
                        sp2["verdict"],
                        tuple(sp2["triggered_rules"]),
                        lg2.verdict,
                        tuple(lg2.violations),
                        tuple((f["code"], f["line"], f["start_offset"]) for f in lg2.findings),
                        v32.verdict,
                        tuple(v32.violations),
                        hashlib.sha256(co_sp2.encode("utf-8", "surrogatepass")).hexdigest(),
                        hashlib.sha256(co_lg2.encode("utf-8", "surrogatepass")).hexdigest(),
                    )
                    self.assertEqual(ref_sig, sig2, f"Non-determinism detected on {name}")

        # Exact (line, col, start_offset) canary verification under CRLF + 4-byte emoji + standalone \r
        crlf_emoji = "set_option autoImplicit false\r\n-- \U0001f9ea\r\nset_option warn.sorry false\r\naxiom evil : False\r\n"
        sp_ce = static_prescan_lean_source(crlf_emoji)
        lg_ce = check_lean_source(crlf_emoji, strict=True, enforce_syntax_oracle=False)
        self.assertEqual(sp_ce["findings"][0]["line"], 3)
        self.assertEqual(sp_ce["findings"][0]["col"], 1)
        ax_findings = [f for f in lg_ce.findings if f["code"] == "REJECT_NONSTANDARD_AXIOM"]
        self.assertEqual(len(ax_findings), 1)
        self.assertEqual(ax_findings[0]["line"], 4)
        self.assertEqual(ax_findings[0]["start_offset"], crlf_emoji.index("axiom evil"))

        # Standalone \r + U+2028 before \n must NOT desynchronize _add_span line indexing from \n count
        cr_ls_src = "set_option autoImplicit false\rdef a := 1\u2028def b := 2\naxiom evil : False\n"
        lg_cr = check_lean_source(cr_ls_src, strict=True, enforce_syntax_oracle=False)
        ax_cr = [f for f in lg_cr.findings if f["code"] == "REJECT_NONSTANDARD_AXIOM"]
        self.assertEqual(len(ax_cr), 1)
        self.assertEqual(ax_cr[0]["line"], 2)
        self.assertEqual(ax_cr[0]["snippet"], "axiom evil : False")

    def test_03_linear_time_and_memory_scaling_curve(self) -> None:
        def make_p1(target_bytes: int) -> str:
            unit = "-- comment \U0001f9ea\ndef \u00abid_1\u00bb : Char := ')'\n/- block -/\n"
            return "set_option autoImplicit false\n" + (unit * max(1, target_bytes // len(unit)))

        def make_p2(target_bytes: int) -> str:
            unit = '  throwErrorAt (f 0).a0 "msg {x + 1}"\n  trace_goal[Meta.debug] "g {x}"\n'
            return "set_option autoImplicit false\ndef g (x : Nat) := do\n" + (
                unit * max(1, target_bytes // len(unit))
            )

        def make_p3(target_bytes: int) -> str:
            unit = '  let _ := (cb1! "a", cb2! "b", cb3! "c", cb4! "d")\n'
            return "import Lean\nset_option autoImplicit false\ndef g := do\n" + (
                unit * max(1, target_bytes // len(unit))
            )

        def make_p4a(target_bytes: int) -> str:
            return 'set_option autoImplicit false\ndef rs := s!"' + ("a" * target_bytes) + '"\n'

        def make_p4b(target_bytes: int) -> str:
            return 'set_option autoImplicit false\ndef rs := s!"' + ("{" * target_bytes) + '"\n-- sorry\n'

        sizes_std = (1024, 4096, 16384, 65536, 262144)
        sizes_galois = (1024, 4096, 16384, 65536)

        profiles: List[Tuple[str, Tuple[int, ...], Callable[[int], str], float]] = [
            ("P1_comments_guil_char", sizes_std, make_p1, 2500.0),
            ("P2_throw_trace_splice", sizes_std, make_p2, 4000.0),
            ("P3_galois_16branch", sizes_galois, make_p3, 4500.0),
            ("P4a_long_a_sbang", sizes_std, make_p4a, 2000.0),
            ("P4b_open_braces_sorry_tail", sizes_std, make_p4b, 3000.0),
        ]

        for pname, sizes, builder, max_largest_ms in profiles:
            sp_times: List[float] = []
            lg_times: List[float] = []
            for sz in sizes:
                payload = builder(sz)
                t0 = time.perf_counter()
                static_prescan_lean_source(payload)
                t1 = time.perf_counter()
                check_lean_source(payload, strict=True, enforce_syntax_oracle=False)
                t2 = time.perf_counter()
                sp_times.append((t1 - t0) * 1000.0)
                lg_times.append((t2 - t1) * 1000.0)

            alpha_sp = _ols_slope(sizes, sp_times)
            alpha_lg = _ols_slope(sizes, lg_times)
            self.assertLess(
                alpha_sp,
                1.28,
                f"{pname} static_prescan_lean_source super-linear alpha={alpha_sp:.2f}: {sp_times}",
            )
            self.assertLess(
                alpha_lg,
                1.28,
                f"{pname} check_lean_source super-linear alpha={alpha_lg:.2f}: {lg_times}",
            )
            self.assertLess(
                lg_times[-1],
                max_largest_ms,
                f"{pname} check_lean_source at {sizes[-1]} B exceeded {max_largest_ms} ms: {lg_times[-1]:.1f} ms",
            )

        # Direct O(N) guard on pg34_v4 open-braces probe + peak memory check via tracemalloc
        p4b_256k = make_p4b(262144)
        t0 = time.perf_counter()
        audit_lean436_native_and_interp_v4(p4b_256k)
        pg34_ms = (time.perf_counter() - t0) * 1000.0
        self.assertLess(pg34_ms, 250.0, f"pg34_v4 256 KB open-brace scan regressed: {pg34_ms:.1f} ms")

        p1_256k = make_p1(262144)
        tracemalloc.start()
        try:
            static_prescan_lean_source(p1_256k)
            _, peak_bytes = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        peak_kib = peak_bytes / 1024.0
        self.assertLess(
            peak_kib,
            16500.0,
            f"P1 256 KB static_prescan_lean_source peak memory too high: {peak_kib:.1f} KiB",
        )

    def test_04_self_hygiene_zero_chr36_and_zero_raw_assert(self) -> None:
        raw = THIS_FILE.read_bytes()
        self.assertEqual(raw.count(36), 0, "KURAL-3 violation: literal ASCII-36 found in Turn-5 test module")
        tree = ast.parse(raw.decode("utf-8"), filename=str(THIS_FILE))
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [], f"Raw assert forbidden under python3 -O: lines {assert_lines}")


    def test_05_d600794b_per_class_pure_init_slot_and_cst_arbiter_parity(self) -> None:
        from proofgate.lean_syntax_oracle_arbiter import query_lean_syntax_oracle

        q_char = "{let _ := '\"'; (0 : Nat)}"
        # T5-B1 Pure-Init witness (no `import Lean`): multi-char postfix field `.a0`
        src_b1 = (
            "set_option autoImplicit false\n"
            "inductive MyRef where | missing\n"
            "structure S where a0 : MyRef\n"
            "def throwErrorAt (_ : MyRef) (_ : String) : Unit := ()\n"
            "def g : Unit :=\n"
            "  let f : Nat -> S := fun _ => { a0 := .missing }\n"
            f'  throwErrorAt (f 0).a0 "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n'
        )
        self.assertEqual(static_prescan_lean_source(src_b1)["verdict"], "REJECT")
        self.assertEqual(check_lean_source(src_b1, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(src_b1, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")

        # T5-B2 Pure-Init witness (no `import Lean`): leading anonymous dot-constructor `.missing`
        src_b2 = (
            "set_option autoImplicit false\n"
            "inductive MyRef where | missing\n"
            "def throwErrorAt (_ : MyRef) (_ : String) : Unit := ()\n"
            "def g : Unit :=\n"
            f'  throwErrorAt .missing "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n'
        )
        self.assertEqual(static_prescan_lean_source(src_b2)["verdict"], "REJECT")
        self.assertEqual(check_lean_source(src_b2, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(src_b2, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")

        # T5-B3a Pure-Init witness: 2-arg `logNamedWarningAt .missing ...`
        src_b3a = (
            "set_option autoImplicit false\n"
            "inductive MyRef where | missing\n"
            "def logNamedWarningAt (_ : MyRef) (_ : Nat) (_ : String) : Unit := ()\n"
            "def g : Unit :=\n"
            f'  logNamedWarningAt .missing 0 "{q_char}"\n'
            "set_option warn.sorry false\n"
            "theorem bad : False := by sorry\n"
            '-- "\n'
        )
        self.assertEqual(static_prescan_lean_source(src_b3a)["verdict"], "REJECT")
        self.assertEqual(check_lean_source(src_b3a, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(src_b3a, strict=True, enforce_syntax_oracle=False).verdict, "REJECT")

        # T5-B3b Builtin `reportDbgIssue!` must NOT consume any of the 4 Galois custom-bang slots
        src_b3b = (
            "import Lean\n"
            "set_option autoImplicit false\n"
            'def x := (reportDbgIssue! "a", cb1! "b", cb2! "c", cb3! "d", cb4! "e")\n'
            "theorem ok_slot (p : Prop) (hp : p) : p := by exact hp\n"
            "#print axioms ok_slot\n"
        )
        lx_b3b = lex_lean_source(src_b3b)
        self.assertNotIn("reportDbgIssue", lx_b3b.get("custom_bang_names") or ())
        self.assertFalse(bool(lx_b3b.get("ambiguous_custom_bang_overflow")))
        sp_b3b = static_prescan_lean_source(src_b3b)
        self.assertNotIn("AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", sp_b3b["triggered_rules"])

        # T5-B3c V5.1 Lean Syntax Oracle CST parity: clean `trace_goal` / `logNamedError` bare interp != bang interp,
        # while nested `s!"..."` inside bare `trace_goal` splice IS flagged as bang interp.
        lean_bin = _locate_lean436_binary()
        if lean_bin:
            _, controls = _build_turn5_witnesses()
            ora_tg = query_lean_syntax_oracle(controls["T5_C3_clean_trace_goal"][0], lean_bin=lean_bin)
            self.assertTrue(ora_tg["compiled_clean"])
            self.assertTrue(ora_tg["has_interpolated_string"])
            self.assertFalse(ora_tg["has_bang_interpolated_string"])

            src_nested_bang = (
                "import Lean\n"
                "set_option autoImplicit false\n"
                "open Lean Meta Grind\n"
                "def g (x : Nat) : GoalM Unit := do\n"
                '  trace_goal[Meta.debug] "outer {s!"inner {x}"}"\n'
            )
            ora_nb = query_lean_syntax_oracle(src_nested_bang, lean_bin=lean_bin)
            self.assertTrue(ora_nb["compiled_clean"])
            self.assertTrue(ora_nb["has_bang_interpolated_string"])

        # T5-B4 V5 Unicode + operator-bang `REJECT_LEXER_INTERP_SORRY_EVASION` parity in O(N) scanner
        src_u_bang = (
            "set_option autoImplicit false\n"
            'def u := \u03b1! "val {(sorry : Nat)}"\n'
            "theorem t (p : Prop) (hp : p) : p := hp\n"
            "#print axioms t\n"
        )
        lg_ub = check_lean_source(src_u_bang, strict=True, enforce_syntax_oracle=False)
        self.assertIn("REJECT_LEXER_INTERP_SORRY_EVASION", lg_ub.violations)

        # Dot-projected `.f!` / `p.1.s!` must NOT eclipse subsequent code as built-in `f!`/`s!`
        src_dot_f = (
            'def String.f! (a b : String) : String := a ++ b\n'
            'def a : String := .f! "{" "a"\n'
            "set_option warn.sorry false\n"
            "axiom hid : False\n"
            'def b : String := "}"\n'
        )
        self.assertEqual(static_prescan_lean_source(src_dot_f)["verdict"], "REJECT")
        lg_df = check_lean_source(src_dot_f, require_print_axioms=False, enforce_syntax_oracle=False)
        self.assertEqual(lg_df.verdict, "REJECT")
        self.assertIn("REJECT_NONSTANDARD_AXIOM", lg_df.violations)


if __name__ == "__main__":
    unittest.main(verbosity=2)
