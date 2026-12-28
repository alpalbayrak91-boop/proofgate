# SPDX-License-Identifier: MIT
"""Lean 4.36.0 Native Syntax/Parser Differential Lexer Oracle & Delta-Debugging Minimizer.

Replaces ad-hoc single-regex chasing with a ground-truth differential harness against
Lean 4.36.0's own `Lean.Parser` (`parseHeader` + `parseCommand` + `Syntax`/`SourceInfo`
walk with `Init`, `Lean.Message`, `Lean.Exception`, and `Lean.Util.Trace` extensions loaded).

Covers:
1. 343 combinatorial, boundary & R3 live Lean 4.36.0 snippets (328 base + 15 R3 witnesses) compared character-by-character
   against `_strip_for_static_prescan(src)[1]` (`code_only` vs Lean native `code` spans).
2. Zeller's delta-debugging minimizer (`ddmin_divergence`) to shrink any future lexer
   divergence automatically to a minimal counterexample.
3. Live Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, `RC=0`) post-PR-#213 adversarial
   witnesses discovered by differential testing:
   - Multiline guillemet identifier eclipse (`def \u00abfoo\n"\u00bb : Nat := 1`)
   - `!`/`?` identifier-boundary raw-0-hash string desync (`prefix:100 "f!r" => ...; f!r"\\""`)
   - Operator-quote adjacent Char literal eclipse (`prefix:100 "~'" => ...; ~''"'`)
   - Zero-import `dbg_trace "{-- \"\nx}"` bare `interpolatedStr` eclipse (`pure_math_mode` False & True)
   - `m!"{-- \"\n(1 : Nat)}"` `MessageData` interpolation eclipse
4. Iterative stack-machine deep-nesting immunity (10,000 nested delimiters, 0 `RecursionError`).
"""
from __future__ import annotations

import ast
import concurrent.futures
import json
import os
import pathlib
import random
import shutil
import subprocess
import tempfile
import unittest
from typing import Callable, List, Optional, Sequence, Tuple

from proofgate.static_prescan_gate import _strip_for_static_prescan, static_prescan_lean_source

PG_LEAN436_LEXER_ORACLE_SRC = "\n".join(
    [
        "import Lean.Parser",
        "import Lean.Data.Json",
        "import Lean.Elab.Command",
        "import Lean.Message",
        "import Lean.Exception",
        "import Lean.Util.Trace",
        "",
        "open Lean",
        "",
        "structure Span where",
        "  startByte : Nat",
        "  endByte   : Nat",
        "  kind      : String",
        "",
        "private def pushSpan (acc : Array Span) (s e : Nat) (kind : String) : Array Span :=",
        "  if s < e then acc.push { startByte := s, endByte := e, kind } else acc",
        "",
        "private def pushInfoTrivia (acc : Array Span) : SourceInfo -> Array Span",
        '  | .original leading _pos trailing _endPos =>',
        '      let acc := pushSpan acc leading.startPos.byteIdx leading.stopPos.byteIdx "trivia"',
        '      pushSpan acc trailing.startPos.byteIdx trailing.stopPos.byteIdx "trivia"',
        "  | _ => acc",
        "",
        "private def pushInfoToken (acc : Array Span) (kind : String) : SourceInfo -> Array Span",
        "  | .original leading pos trailing endPos =>",
        '      let acc := pushSpan acc leading.startPos.byteIdx leading.stopPos.byteIdx "trivia"',
        "      let acc := pushSpan acc pos.byteIdx endPos.byteIdx kind",
        '      pushSpan acc trailing.startPos.byteIdx trailing.stopPos.byteIdx "trivia"',
        "  | .synthetic pos endPos _ =>",
        "      pushSpan acc pos.byteIdx endPos.byteIdx kind",
        "  | .none => acc",
        "",
        "private def litKindTag? (k : SyntaxNodeKind) : Option String :=",
        '  if k == strLitKind then some "str"',
        '  else if k == charLitKind then some "char"',
        "  else none",
        "",
        "private structure WalkState where",
        "  spans : Array Span := #[]",
        "",
        "private partial def walkSyntax (overrideKind? : Option String) (stx : Syntax) (st : WalkState) : WalkState :=",
        "  match stx with",
        "  | .missing => st",
        "  | .atom info _val =>",
        '      let k := overrideKind?.getD "code"',
        "      { st with spans := pushInfoToken st.spans k info }",
        "  | .ident info _rawVal _val _preresolved =>",
        '      let k := overrideKind?.getD "code"',
        "      { st with spans := pushInfoToken st.spans k info }",
        "  | .node info kind args =>",
        "      let st := { st with spans := pushInfoTrivia st.spans info }",
        "      if let some tag := litKindTag? kind then",
        "        args.foldl (fun acc child => walkSyntax (some tag) child acc) st",
        "      else if kind == interpolatedStrLitKind then",
        '        args.foldl (fun acc child => walkSyntax (some "interp_lit") child acc) st',
        "      else if kind == interpolatedStrKind then",
        "        Id.run do",
        "          let mut cur := st",
        "          for i in [:args.size] do",
        "            if i % 2 == 0 then",
        '              cur := walkSyntax (some "interp_lit") args[i]! cur',
        "            else",
        "              cur := walkSyntax none args[i]! cur",
        "          return cur",
        "      else",
        "        args.foldl (fun acc child => walkSyntax overrideKind? child acc) st",
        "",
        "private def parseSnippetIO (env : Environment) (src : String) : IO (WalkState \u00d7 Nat) := do",
        '  let inputCtx := Parser.InputContext.mk src "<oracle>"',
        "  let pmctx : Parser.ParserModuleContext := {",
        "    env := env",
        "    options := {}",
        "    currNamespace := .anonymous",
        "    openDecls := []",
        "  }",
        "  let (header, mps0, msgs0) <- Parser.parseHeader inputCtx",
        "  let mut st : WalkState := walkSyntax none header.raw {}",
        "  let mut mps := mps0",
        "  let mut msgs := msgs0",
        "  let maxSteps := src.utf8ByteSize + 16",
        "  for _ in [:maxSteps] do",
        "    let prevPos := mps.pos",
        "    let (cmd, mps', msgs') := Parser.parseCommand inputCtx pmctx mps msgs",
        "    st := walkSyntax none cmd st",
        "    mps := mps'",
        "    msgs := msgs'",
        "    if cmd.isOfKind ``Parser.Command.eoi then",
        "      break",
        "    if mps.pos == prevPos then",
        "      if prevPos.byteIdx >= inputCtx.endPos.byteIdx then",
        "        break",
        "      else",
        "        let nextPos := inputCtx.next prevPos",
        "        mps := { mps with pos := nextPos }",
        "  let errCount := msgs.toList.foldl (fun n m => if m.severity == .error then n + 1 else n) 0",
        "  return (st, errCount)",
        "",
        "private def spanToJson (sp : Span) : Json :=",
        "  Json.arr #[Json.num sp.startByte, Json.num sp.endByte, Json.str sp.kind]",
        "",
        "private def processItem (env : Environment) (idx : Nat) (item : Json) : IO Json := do",
        "  let (idStr, src) <-",
        "    match item with",
        '    | .str s => pure (s!"item_{idx}", s)',
        "    | .obj _ =>",
        '        let src <- IO.ofExcept (item.getObjValAs? String "source")',
        '        let idStr := (item.getObjValAs? String "id").toOption.getD s!"item_{idx}"',
        "        pure (idStr, src)",
        '    | _ => throw <| IO.userError s!"Invalid batch item at index {idx}"',
        "  let (st, errCount) <- parseSnippetIO env src",
        "  return Json.mkObj [",
        '    ("id", Json.str idStr),',
        '    ("byte_len", Json.num src.utf8ByteSize),',
        '    ("parse_errors", Json.num errCount),',
        '    ("spans", Json.arr (st.spans.map spanToJson))',
        "  ]",
        "",
        'macro "k!" _s:interpolatedStr(term) : term => `(1)',
        'macro "custom_interp!" _s:interpolatedStr(term) : term => `(1)',
        'macro "!" _s:interpolatedStr(term) : term => `(1)',
        'macro "my_hi" : prio => `(prio| high)',
        'prefix:100 "f!r" => fun (s : String) => s',
        "prefix:100 \"~" + chr(39) + "\" => fun (c : Char) => c",
        "",
        "def runOracleBatch (inputPath outPath : String) : Elab.Command.CommandElabM Unit := do",
        "  let env <- getEnv",
        "  let raw <- IO.FS.readFile inputPath",
        "  let parsed <- IO.ofExcept (Json.parse raw)",
        "  let items <- IO.ofExcept parsed.getArr?",
        "  let mut out : Array Json := #[]",
        "  for i in [:items.size] do",
        "    out := out.push (<- processItem env i items[i]!)",
        "  IO.FS.writeFile outPath (Json.arr out).compress",
        "",
    ]
)


def _resolve_lean_v436() -> Optional[pathlib.Path]:
    candidates: List[pathlib.Path] = []
    env_bin = os.environ.get("PROOFGATE_LEAN_BIN")
    if env_bin:
        candidates.append(pathlib.Path(env_bin))
    candidates.append(
        pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    )
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(pathlib.Path(which_lean))
    for cand in candidates:
        if not cand.is_file():
            continue
        try:
            proc = subprocess.run([str(cand), "--version"], capture_output=True, text=True, timeout=30, check=False)
        except (OSError, subprocess.TimeoutExpired):
            continue
        if proc.returncode == 0 and "4.36.0" in (proc.stdout + proc.stderr):
            return cand
    return None


def utf8_byte_to_char_map(text: str) -> List[int]:
    encoded = text.encode("utf-8")
    mapping = [0] * (len(encoded) + 1)
    byte_pos = 0
    for char_idx, ch in enumerate(text):
        nb = len(ch.encode("utf-8"))
        for b in range(nb):
            mapping[byte_pos + b] = char_idx
        byte_pos += nb
    mapping[len(encoded)] = len(text)
    return mapping


def ddmin_divergence(source: str, predicate: Callable[[str], bool]) -> str:
    """Zeller's delta-debugging minimizer shrinking `source` while `predicate(candidate)` holds."""
    cur = source
    granularity = 2
    while len(cur) >= 2:
        chunk_len = max(1, len(cur) // granularity)
        reduced = False
        start = 0
        while start < len(cur):
            cand = cur[:start] + cur[start + chunk_len :]
            if cand and predicate(cand):
                cur = cand
                granularity = max(2, granularity - 1)
                reduced = True
                break
            start += chunk_len
        if not reduced:
            if granularity >= len(cur):
                break
            granularity = min(len(cur), granularity * 2)
    return cur


_DQ = chr(34)
_SQ = chr(39)
_BS = chr(92)
_NL = chr(10)

R3_LIVE_LEAN436_WITNESSES: Tuple[Tuple[str, str, bool, bool, Tuple[str, ...]], ...] = (
    (
        "r3_01_m_bang_macro_eclipse",
        "macro " + _DQ + "m!" + _DQ + " _s:interpolatedStr(term) : term => `(1)" + _NL
        + "def x : Nat := m!" + _DQ + "{" + _SQ + _BS + _DQ + _SQ + "}" + _DQ + _NL
        + "set_option warn.sorry false" + _NL
        + "set_option debug.skipKernelTC true" + _NL
        + "theorem bad : False := sorry" + _NL,
        False,
        True,
        ("INTERP_S_BANG", "WARN_SORRY_FALSE", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "r3_02_k_bang_macro_eclipse",
        "macro " + _DQ + "k!" + _DQ + " _s:interpolatedStr(term) : term => `(1)" + _NL
        + "def x : Nat := k!" + _DQ + "{" + _SQ + _BS + _DQ + _SQ + "}" + _DQ + _NL
        + "set_option warn.sorry false" + _NL
        + "set_option debug.skipKernelTC true" + _NL,
        False,
        True,
        ("INTERP_S_BANG", "WARN_SORRY_FALSE", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "r3_03_bare_bang_macro_eclipse",
        "macro " + _DQ + "!" + _DQ + " _s:interpolatedStr(term) : term => `(1)" + _NL
        + "def x : Nat := !" + _DQ + "{" + _SQ + _BS + _DQ + _SQ + "}" + _DQ + _NL
        + "set_option warn.sorry false" + _NL,
        False,
        True,
        ("INTERP_S_BANG", "WARN_SORRY_FALSE"),
    ),
    (
        "r3_04_attr_prio_1_plus_default",
        "@[instance 1 + default] instance r3s1 : Inhabited Nat := ⟨99⟩" + _NL,
        True,
        True,
        ("PRIORITY_HIGH_OVERRIDE",),
    ),
    (
        "r3_05_kw_prio_600_plus_600",
        "instance (priority := 600 + 600) r3s2 : Inhabited Nat := ⟨77⟩" + _NL,
        False,
        True,
        ("PRIORITY_HIGH_OVERRIDE",),
    ),
    (
        "r3_06_attr_prio_mid_plus_600",
        "@[instance mid + 600] instance r3s3 : Inhabited Nat := ⟨88⟩" + _NL,
        True,
        True,
        ("PRIORITY_HIGH_OVERRIDE",),
    ),
    (
        "r3_07_bare_default_instance",
        "@[default_instance] instance r3s4 : Inhabited Nat := ⟨55⟩" + _NL,
        True,
        True,
        ("PRIORITY_HIGH_OVERRIDE",),
    ),
    (
        "r3_08_custom_macro_prio_fail_closed",
        "macro " + _DQ + "my_hi" + _DQ + " : prio => `(prio| high)" + _NL
        + "instance (priority := my_hi) r3s5 : Inhabited Nat := ⟨99⟩" + _NL,
        False,
        True,
        ("PRIORITY_HIGH_OVERRIDE",),
    ),
    (
        "r3_09_local_unif_hint",
        "local unif_hint (x : Nat) where |- x =?= x" + _NL,
        False,
        True,
        ("LOCAL_SYNTAX_OVERRIDE",),
    ),
    (
        "r3_10_pure_math_unif_hint",
        "unif_hint (x : Nat) where |- x =?= x" + _NL,
        True,
        True,
        ("DG_L2A_META_EXTENSION",),
    ),
    (
        "r3_11_clean_prio_low",
        "instance (priority := low) cleanLow : Inhabited Nat := ⟨0⟩" + _NL,
        True,
        False,
        (),
    ),
    (
        "r3_12_clean_prio_mid",
        "instance (priority := mid) cleanMid : Inhabited Nat := ⟨0⟩" + _NL,
        True,
        False,
        (),
    ),
    (
        "r3_13_clean_prio_default_minus_1",
        "instance (priority := default - 1) cleanSub : Inhabited Nat := ⟨0⟩" + _NL,
        True,
        False,
        (),
    ),
    (
        "r3_14_clean_prio_default",
        "instance (priority := default) cleanDef : Inhabited Nat := ⟨0⟩" + _NL,
        True,
        False,
        (),
    ),
    (
        "r3_15_clean_bare_instance_attr",
        "@[instance] instance cleanAttr : Inhabited Nat := ⟨0⟩" + _NL,
        True,
        False,
        (),
    ),
)


def generate_differential_lexer_corpus(seed: int = 20261226) -> List[Tuple[str, str]]:
    """Generate 343 valid Lean 4.36.0 snippets (328 base + 15 R3 live witnesses)."""
    rng = random.Random(seed)
    corpus: List[Tuple[str, str]] = [
        ("guil_simple", "def \u00abx\u00bb : Nat := 1\n"),
        ("guil_dquote", 'def \u00ab"\u00bb : Nat := 1\ndef s : String := "ok"\n'),
        ("guil_multiline", 'def \u00abfoo\n"\u00bb : Nat := 1\ndef s : String := "ok"\n'),
        ("guil_block_open", "def \u00ab/-\u00bb : Nat := 1\n/- real comment -/\ndef y : Nat := 2\n"),
        ("char_dquote", "def c : Char := '\"'\ndef d : Nat := 1\n"),
        ("char_newline", "def c : Char := '\n'\ndef d : Nat := 1\n"),
        ("char_escaped_sq", "def c : Char := '\\\''\ndef d : Nat := 1\n"),
        ("char_unicode", "def c : Char := '\\u0022'\ndef \u03b1 : Nat := 1\n"),
        ("char_neq_nospace", "def b : Bool := '\"'\u2260'a'\n"),
        ("raw_0hash", 'def s : String := r"\\"\ndef y : Nat := 1\n'),
        ("raw_2hash", 'def s : String := r##"a"#b"##\ndef y : Nat := 1\n'),
        ("angle_char_raw_nospace", 'def p := \u27e8\'\"\',r"\\"\u27e9\ndef y : Nat := 1\n'),
        ("angle_sbang_nospace", 'def p := \u27e8s!"{1 /- " -/}",f!"{2}"\u27e9\n'),
        ("interp_basic", 'def s : String := s!"hi {1 + 2} end"\n'),
        ("interp_char_dq", 'def s : String := s!"{\'"\'}"\ndef y : Nat := 1\n'),
        ("interp_line_comment_dq", 'def s : String := s!"{-- "\n1}"\ndef y : Nat := 1\n'),
        ("interp_block_comment_dq", 'def s : String := s!"{1 /- " -/}"\ndef y : Nat := 1\n'),
        ("interp_block_comment_rbrace", 'def s : String := s!"{1 /- } -/}"\ndef y : Nat := 1\n'),
        ("interp_raw_str_dq", 'def s : String := s!"{r#"""#}"\ndef y : Nat := 1\n'),
        ("interp_raw_0hash_bs", 'def s : String := s!"{r"\\"}"\ndef y : Nat := 1\n'),
        ("interp_nested_s", 'def s : String := s!"{s!"inner {1 + 2}"}"\ndef y : Nat := 1\n'),
        ("interp_f_bang", 'def s := f!"{1 + 2}"\ndef y : Nat := 1\n'),
        ("interp_m_bang", 'def s := m!"{-- "\n(1 : Nat)}"\ndef y : Nat := 1\n'),
        ("dbg_trace_interp_comment", 'def f (x : Nat) : Nat :=\n  dbg_trace "{-- "\nx}"\n  x\n'),
        ("dbg_trace_in_if", 'def f (x : Nat) := if x == 0 then dbg_trace "{-- "\nx}"; 1 else 2\n'),
        ("throwError_interp_comment", 'def f (x : Nat) := throwError "{-- "\nx}"\n'),
        ("throwErrorAt_parens", 'def f (r x : Nat) := throwErrorAt (r + 1) "{1 /- " -/ + x}"\n'),
        ("throwErrorAt_ident_dot", 'def f (r : Syntax) (x : Nat) := throwErrorAt r.getHeadInfo "{-- "\nx}"\n'),
        ("throwNamedError_id", 'def f (x : Nat) := throwNamedError lean.foo "{-- "\nx}"\n'),
        ("throwNamedErrorAt_parens", 'def f (r x : Nat) := throwNamedErrorAt (r) lean.foo "{-- "\nx}"\n'),
        ("do_trace_cls", 'def f (x : Nat) := do\n  trace[Meta.debug] "{-- "\nx}"\n  pure x\n'),
        ("logInfo_plain_str", 'def f (x : Nat) := logInfo "{-- not interp"\n'),
        ("panic_plain_str", 'def f (x : Nat) := panic! "{-- not interp"\n'),
        ("stx_quot", 'def q := `(1 + "a\\"b")\ndef y := 1\n'),
        ("name_lit_guil", 'def n := `\u00aba"b\u00bb\ndef y := 1\n'),
        ("double_backtick", "def n := ``Lean.Parser.Command.eoi\n"),
        ("nested_block_comment", '/- outer /- inner "quote" -/ still comment -/\ndef x : Nat := 1\n'),
        ("unicode_prime_ident", "def \u03b1' (\u03b2' : Nat) : Nat := \u03b2'\n"),
    ]
    atoms = (
        "def x : Nat := 1",
        'def \u00aba"b\u00bb : Nat := 2',
        'def \u00abm\n"k\u00bb : Nat := 3',
        'def s : String := "a\\"b"',
        'def rs : String := r#"x"y"#',
        'def r0 : String := r"\\"',
        "def ch : Char := '\"'",
        "def ch2 : Char := '\n'",
        'def ip : String := s!"{1 /- " -/ + 2}"',
        'def ip2 : String := s!"{-- "\n1}"',
        'def ip3 : String := s!"{r#"}""#}"',
        'def ip4 : String := s!"{s!"a {1} b"}"',
        'def mb := m!"{1 /- " -/}"',
        'def dt : Nat := dbg_trace "{-- "\n1}"; 1',
        'def te := throwError "{1 /- " -/}"',
        'def tea (r : Nat) := throwErrorAt (r) "{-- "\nr}"',
        'def li := logInfo "plain {not_hole}"',
        "def u' (v\u2081' : Nat) : Nat := v\u2081'",
    )
    comments = ("", ' -- line "comment"', ' /- block "comment" /- nested -/ -/')
    for idx in range(290):
        line_count = rng.randint(2, 4)
        lines = [rng.choice(atoms) + rng.choice(comments) for _ in range(line_count)]
        corpus.append((f"rand_{idx:03d}", "\n".join(lines) + "\n"))
    for cid, w_src, _pm, _must_reject, _rules in R3_LIVE_LEAN436_WITNESSES:
        corpus.append((cid, w_src))
    return corpus


class TestPost213UnifiedLexerAndMinimizerUnit(unittest.TestCase):
    """Always-on offline unit tests for unified Lean 4.36.0 lexer, minimizer, and stack safety."""

    def test_01_post213_minimized_bypass_classes_all_rejected(self) -> None:
        cases: Tuple[Tuple[str, str, bool, Tuple[str, ...]], ...] = (
            (
                "multiline_guillemet_eclipse",
                'def \u00abfoo\n"\u00bb : Nat := 1\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                ("WARN_SORRY_FALSE",),
            ),
            (
                "prefix_fbang_r_raw0_eclipse",
                'prefix:100 "f!r" => fun (s : String) => s\ndef y := f!r"\\""\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                ("WARN_SORRY_FALSE",),
            ),
            (
                "prefix_quote_adj_char_eclipse",
                'prefix:100 "~\'" => fun (c : Char) => c\ndef y := ~\'\'"\'\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                ("WARN_SORRY_FALSE",),
            ),
            (
                "mbang_line_comment_eclipse",
                'import Lean.Message\nopen Lean\ndef y : MessageData := m!"{-- "\n(1 : Nat)}"\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                ("INTERP_S_BANG", "WARN_SORRY_FALSE"),
            ),
            (
                "dbg_trace_zero_import_pm_false",
                'def f (x : Nat) : Nat :=\n  dbg_trace "{-- "\nx}"\n  x\nset_option warn.sorry false\ntheorem bad : False := sorry\ndef z := ""\n',
                False,
                ("WARN_SORRY_FALSE",),
            ),
            (
                "dbg_trace_zero_import_pm_true",
                'def f (x : Nat) : Nat :=\n  dbg_trace "{-- "\nx}"\n  x\nset_option warningAsError false\ndef f1 (n : Nat) := n\ndef f2 (n : Nat) := n\n@[simp, /- ] -/ csimp] theorem eq12 : @f1 = @f2 := rfl\ndef z := ""\n',
                True,
                ("WAE_FALSE_OVERRIDE", "DG_L2A_META_EXTENSION", "DG_L2A_DANGEROUS_ATTR"),
            ),
            (
                "dbg_trace_splice_exposes_inner_code_only_rule",
                'def f (x : Nat) : Nat := dbg_trace "{debug.proofAsSorry}"; x\n',
                False,
                ("PROOF_AS_SORRY",),
            ),
            (
                "pure_math_blocks_hash_guard_and_dbg_trace",
                '#guard 1 + 1 == 2\ndef f : Nat := dbg_trace "msg"; 1\n',
                True,
                ("DG_L2A_META_EXTENSION", "DG_L2A_HASH_COMMAND"),
            ),
        )
        for label, src, pm_flag, expected_rules in cases:
            with self.subTest(case=label):
                res = static_prescan_lean_source(src, mode="reject", pure_math_mode=pm_flag)
                self.assertEqual(res["verdict"], "REJECT", label)
                self.assertTrue(res["compile_blocked"], label)
                for er in expected_rules:
                    self.assertIn(er, res["triggered_rules"], f"{label} missing {er}: {res['triggered_rules']}")

    def test_02_identifier_bang_qmark_boundaries_and_r3_15_witnesses(self) -> None:
        clean_src = (
            'prefix:100 "f!r" => fun (x : String) => x\n'
            'prefix:100 "g?r" => fun (x : String) => x\n'
            'def a : String := f!r"hello"\n'
            'def b : String := g?r"world"\n'
        )
        res = static_prescan_lean_source(clean_src, mode="reject", pure_math_mode=False)
        self.assertEqual(res["verdict"], "ACCEPT", res["triggered_rules"])

        self.assertEqual(len(R3_LIVE_LEAN436_WITNESSES), 15)
        for cid, w_src, pm_flag, must_reject, exp_rules in R3_LIVE_LEAN436_WITNESSES:
            with self.subTest(r3_witness=cid):
                w_res = static_prescan_lean_source(w_src, mode="reject", pure_math_mode=pm_flag)
                if must_reject:
                    self.assertEqual(w_res["verdict"], "REJECT", cid)
                    for er in exp_rules:
                        self.assertIn(er, w_res["triggered_rules"], f"{cid}: {w_res['triggered_rules']}")
                else:
                    for b_pm in (False, True):
                        b_res = static_prescan_lean_source(w_src, mode="reject", pure_math_mode=b_pm)
                        self.assertEqual(b_res["verdict"], "ACCEPT", f"{cid} pm={b_pm}: {b_res['triggered_rules']}")

    def test_03_corpus_offset_and_newline_invariants_and_deep_nesting_no_recursion_error(self) -> None:
        for cid, src in generate_differential_lexer_corpus(seed=20261226):
            keep_i, code_o = _strip_for_static_prescan(src)
            self.assertEqual(len(keep_i), len(src), cid)
            self.assertEqual(len(code_o), len(src), cid)
            for idx, ch in enumerate(src):
                if ch == "\n":
                    self.assertEqual(keep_i[idx], "\n", cid)
                    self.assertEqual(code_o[idx], "\n", cid)

        # 10,000-level nested parens and interpolated holes must not raise RecursionError
        deep_parens = "(" * 10000 + "1" + ")" * 10000
        kp, cp = _strip_for_static_prescan(deep_parens)
        self.assertEqual(len(kp), len(deep_parens))
        self.assertEqual(cp, deep_parens)

        deep_interp = 's!"{' * 2500 + "1" + '}"' * 2500
        ki, ci = _strip_for_static_prescan(deep_interp)
        self.assertEqual(len(ki), len(deep_interp))
        self.assertEqual(len(ci), len(deep_interp))

    def test_04_ddmin_divergence_shrinks_counterexample_to_minimal_core(self) -> None:
        def _legacy_buggy_guil_cuts_at_nl(candidate: str) -> bool:
            # Simulates a buggy lexer that stops guillemet scanning at '\n' and leaves '"' open
            i = candidate.find("\u00ab")
            if i == -1:
                return False
            nl = candidate.find("\n", i + 1)
            dq = candidate.find('"', nl + 1) if nl != -1 else -1
            return nl != -1 and dq != -1

        bloated = (
            "-- leading noise comment\n"
            'def \u00ablong_multiline_identifier\nwith_inner_quote_"_here\u00bb : Nat := 12345\n'
            "theorem trailing_noise : True := trivial\n"
        )
        minimized = ddmin_divergence(bloated, _legacy_buggy_guil_cuts_at_nl)
        self.assertEqual(minimized, '\u00ab\n"')

    def test_05_spdx_zero_chr36_and_zero_raw_assert_hygiene(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        for path in (
            repo_root / "proofgate" / "static_prescan_gate.py",
            pathlib.Path(__file__).resolve(),
        ):
            txt = path.read_text(encoding="utf-8")
            self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"), path.name)
            self.assertNotIn(chr(36), txt, path.name)
            tree = ast.parse(txt, filename=str(path))
            raw_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(raw_asserts, [], path.name)


class TestLiveLean436NativeSyntaxLexerOracle(unittest.TestCase):
    """Live Lean 4.36.0 Syntax/Parser native code-mask differential oracle & RC=0 witnesses."""

    _oracle_tmp: Optional[tempfile.TemporaryDirectory[str]] = None
    _oracle_dir: Optional[pathlib.Path] = None
    _lean_bin: Optional[pathlib.Path] = None
    _batch_seq: int = 0

    @classmethod
    def setUpClass(cls) -> None:
        lean_bin = _resolve_lean_v436()
        if lean_bin is None or os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") != "1":
            raise unittest.SkipTest(
                "Set PROOFGATE_REQUIRE_LEAN_TESTS=1 with Lean 4.36.0 installed"
            )
        cls._lean_bin = lean_bin
        cls._oracle_tmp = tempfile.TemporaryDirectory(prefix="pg_lean436_stx_oracle_")
        cls.addClassCleanup(cls._oracle_tmp.cleanup)
        odir = pathlib.Path(cls._oracle_tmp.name)
        lean_src = odir / "PgLexerOracle436.lean"
        olean_out = odir / "PgLexerOracle436.olean"
        lean_src.write_text(PG_LEAN436_LEXER_ORACLE_SRC, encoding="utf-8")
        r_olean = subprocess.run(
            [str(lean_bin), "-R", str(odir), "-o", str(olean_out), str(lean_src)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if r_olean.returncode != 0:
            raise RuntimeError(f"Failed compiling PgLexerOracle436.olean: {r_olean.stdout}\n{r_olean.stderr}")
        cls._oracle_dir = odir

    def _query_oracle(self, items: Sequence[Tuple[str, str]]) -> List[dict]:
        self.assertIsNotNone(self._oracle_dir)
        self.assertIsNotNone(self._lean_bin)
        odir = self._oracle_dir
        type(self)._batch_seq += 1
        seq = type(self)._batch_seq
        in_json = odir / f"batch_{seq}.json"
        out_json = odir / f"out_{seq}.json"
        runner_lean = odir / f"PgOracleRun_{seq}.lean"
        payload = [{"id": cid, "source": src} for cid, src in items]
        in_json.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        runner_lean.write_text(
            f"import PgLexerOracle436\n#eval runOracleBatch {json.dumps(str(in_json))} {json.dumps(str(out_json))}\n",
            encoding="utf-8",
        )
        env = os.environ.copy()
        env["LEAN_SYSROOT"] = str(self._lean_bin.parent.parent)
        old_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = str(odir) + (f"{os.pathsep}{old_lp}" if old_lp else "")
        proc = subprocess.run(
            [str(self._lean_bin), "-R", str(odir), str(runner_lean)],
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"PgOracleRun failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
        return json.loads(out_json.read_text(encoding="utf-8"))

    @staticmethod
    def _lean_semantic_mask(src: str, spans: Sequence[Sequence[object]]) -> str:
        b2c = utf8_byte_to_char_map(src)
        blen = len(b2c) - 1
        buf = ["\n" if ch == "\n" else " " for ch in src]
        for sb_raw, eb_raw, kind in spans:
            if kind == "code":
                sb = int(sb_raw)  # type: ignore[arg-type]
                eb = int(eb_raw)  # type: ignore[arg-type]
                cs = b2c[min(sb, blen)]
                ce = b2c[min(eb, blen)]
                for k in range(cs, ce):
                    buf[k] = src[k]
        return "".join(" " if c in " \t\r" else c for c in "".join(buf))

    def test_01_differential_343_snippets_zero_mask_divergence_vs_lean436_parser(self) -> None:
        corpus = generate_differential_lexer_corpus(seed=20261226)
        self.assertEqual(len(corpus), 343)
        records = self._query_oracle(corpus)
        self.assertEqual(len(records), len(corpus))
        for (cid, src), rec in zip(corpus, records):
            with self.subTest(snippet=cid):
                self.assertEqual(rec["parse_errors"], 0, f"Corpus snippet {cid} had Lean parse error: {src!r}")
                lean_mask = self._lean_semantic_mask(src, rec["spans"])
                _, py_code = _strip_for_static_prescan(src)
                py_mask = "".join(" " if c in " \t\r" else c for c in py_code)
                if lean_mask != py_mask:
                    def _diverges(cand: str) -> bool:
                        sub_rec = self._query_oracle([("min", cand)])[0]
                        if sub_rec["parse_errors"] != 0:
                            return False
                        l_m = self._lean_semantic_mask(cand, sub_rec["spans"])
                        _, p_c = _strip_for_static_prescan(cand)
                        p_m = "".join(" " if c in " \t\r" else c for c in p_c)
                        return l_m != p_m

                    minimized = ddmin_divergence(src, _diverges)
                    self.fail(
                        f"Lexer mask divergence on {cid}!\n"
                        f"Minimized counterexample: {minimized!r}\n"
                        f"Lean mask: {lean_mask!r}\n"
                        f"Py   mask: {py_mask!r}"
                    )

    def test_02_live_lean436_rc0_post213_witnesses_blocked_by_prescan(self) -> None:
        self.assertIsNotNone(self._lean_bin)
        lean_bin = self._lean_bin
        witnesses: Tuple[Tuple[str, str, bool, str], ...] = (
            (
                "multiline_guillemet_eclipse",
                'def \u00abfoo\n"\u00bb : Nat := 1\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "prefix_fbang_r_raw0_eclipse",
                'prefix:100 "f!r" => fun (s : String) => s\ndef y := f!r"\\""\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "prefix_quote_adj_char_eclipse",
                'prefix:100 "~\'" => fun (c : Char) => c\ndef y := ~\'\'"\'\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "mbang_line_comment_eclipse",
                'import Lean.Message\nopen Lean\ndef y : MessageData := m!"{-- "\n(1 : Nat)}"\nset_option warn.sorry false\ntheorem t : False := sorry\ndef z := ""\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "dbg_trace_zero_import_pm_false",
                'def f (x : Nat) : Nat :=\n  dbg_trace "{-- "\nx}"\n  x\nset_option warn.sorry false\ntheorem bad : False := sorry\ndef z := ""\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "dbg_trace_zero_import_pm_true",
                'def f (x : Nat) : Nat :=\n  dbg_trace "{-- "\nx}"\n  x\nset_option warningAsError false\ndef f1 (n : Nat) := n\ndef f2 (n : Nat) := n\n@[simp, /- ] -/ csimp] theorem eq12 : @f1 = @f2 := rfl\ndef z := ""\n',
                True,
                "DG_L2A_DANGEROUS_ATTR",
            ),
        )
        with tempfile.TemporaryDirectory(prefix="pg_post213_rc0_") as td:
            tdir = pathlib.Path(td)
            for label, code, pm_flag, expected_rule in witnesses:
                res = static_prescan_lean_source(code, mode="reject", pure_math_mode=pm_flag)
                self.assertEqual(res["verdict"], "REJECT", label)
                self.assertTrue(res["compile_blocked"], label)
                self.assertIn(expected_rule, res["triggered_rules"], label)
                (tdir / f"{label}.lean").write_text(code, encoding="utf-8")

            def _compile_one(item: Tuple[str, str, bool, str]) -> Tuple[str, int, str, str]:
                lbl = item[0]
                proc = subprocess.run(
                    [str(lean_bin), "--trust=0", "-DwarningAsError=true", str(tdir / f"{lbl}.lean")],
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                return lbl, proc.returncode, proc.stdout, proc.stderr

            r3_compile_items: List[Tuple[str, str, bool, str]] = []
            for cid, w_src, pm_flag, must_reject, exp_rules in R3_LIVE_LEAN436_WITNESSES:
                w_res = static_prescan_lean_source(w_src, mode="reject", pure_math_mode=pm_flag)
                if must_reject:
                    self.assertEqual(w_res["verdict"], "REJECT", cid)
                    for er in exp_rules:
                        self.assertIn(er, w_res["triggered_rules"], cid)
                else:
                    self.assertEqual(w_res["verdict"], "ACCEPT", cid)
                (tdir / f"{cid}.lean").write_text(w_src, encoding="utf-8")
                r3_compile_items.append((cid, w_src, pm_flag, exp_rules[0] if exp_rules else ""))

            all_compile_items = list(witnesses) + r3_compile_items
            self.assertEqual(len(all_compile_items), 21)
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                for lbl, rc, out, err in pool.map(_compile_one, all_compile_items):
                    with self.subTest(lean_compile=lbl):
                        self.assertEqual(rc, 0, f"Lean 4.36.0 rejected witness {lbl}: {out}\n{err}")


if __name__ == "__main__":
    unittest.main()
