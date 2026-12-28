#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Turn-4 Regression & Live Lean 4.36.0 Native Token+Kind+Offset Differential Oracle for PR #220 V3.

Upgrades the Turn-3 length/newline check to a true per-token `(kind, start_offset, end_offset, lexeme)`
differential oracle wired directly to Lean 4.36.0's native `Lean.Parser` (`parseHeader` + `parseCommand` +
`Syntax`/`SourceInfo` walk), checking BOTH `static_prescan_gate._strip_for_static_prescan` and
`lean_gate.lex_lean_source` across 1,200 grammar-aware valid Lean 4.36.0 snippets, plus 17 live
`lean --trust=0 -DwarningAsError=true` (`RC=0`) bypass and false-positive witnesses.

KURAL-3 & -O -W error compliant: zero ASCII-36 (`chr(36)`) and zero raw `assert`.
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
import sys
import tempfile
import unittest
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR
if not (REPO_ROOT / "proofgate").is_dir():
    if (THIS_DIR.parent / "proofgate").is_dir():
        REPO_ROOT = THIS_DIR.parent
    elif (THIS_DIR / "proofgate_pr220" / "proofgate").is_dir():
        REPO_ROOT = THIS_DIR / "proofgate_pr220"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.lean_gate import _lex_lean_source_branch, check_lean_source, lex_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.static_prescan_gate import _strip_for_static_prescan, _strip_for_static_prescan_branch, static_prescan_lean_source

_DQ = chr(34)
_SQ = chr(39)
_BS = chr(92)
_NL = chr(10)
_GL = "\u00ab"
_GR = "\u00bb"

_HDR = "import Lean\nopen Lean\nset_option autoImplicit false\n"
_TAIL = "theorem t_ok : True := trivial\n#print axioms t_ok\n"

# (witness_id, lean_src, expected_sp_reject, expected_lg_v3_reject)
TURN4_LIVE_RC0_WITNESSES: Tuple[Tuple[str, str, bool, bool], ...] = (
    (
        "T4_W1_char_rparen_axiom",
        _HDR
        + 'def w1 (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if \')\' == \')\' then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W2_char_rparen_warn_sorry",
        _HDR
        + 'def w2 (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if \')\' == \')\' then tk else tk) "{-- "\nx}"\n'
        + 'set_option warn.sorry false\n-- "\n'
        + _TAIL,
        True,
        True,
    ),
    (
        "T4_W3_char_dquote_axiom",
        _HDR
        + 'def w3 (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := throwErrorAt (if c == \'"\' then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W4_char_escaped_dquote_axiom",
        _HDR
        + 'def w4 (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := throwErrorAt (if c == \'\\"\' then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W5_char_hex29_axiom",
        _HDR
        + 'def w5 (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if \'\\x29\' == \')\' then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W6_raw_str_dquote_axiom",
        _HDR
        + 'def w6 (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if r#"\\""# == "" then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W7_interp_rparen_in_arg_axiom",
        _HDR
        + 'def w7 (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if s!"{")"}" == ")" then tk else tk) "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        True,
        True,
    ),
    (
        "T4_W8_postfix_idx_axiom",
        _HDR
        + 'def w8 (s : Syntax) (x : Nat) : CoreM Unit := throwErrorAt s[0] "{-- "\nx}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W9_postfix_idx_warn_sorry",
        _HDR
        + 'def w9 (s : Syntax) (x : Nat) : CoreM Unit := throwErrorAt s[0] "{-- "\nx}"\n'
        + 'set_option warn.sorry false\n-- "\n'
        + _TAIL,
        True,
        True,
    ),
    (
        "T4_W10_nested_dbg_trace_char_rparen",
        _HDR
        + "def w10 (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := do\n"
        + '  dbg_trace "{let _ : CoreM Unit := throwErrorAt (if c == \')\' then tk else tk) "{-- "\nx}"; 0}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        False,
        True,
    ),
    (
        "T4_W11_nested_dbg_trace_postfix_idx",
        _HDR
        + "def w11 (s : Syntax) (x : Nat) : CoreM Unit := do\n"
        + '  dbg_trace "{let _ : CoreM Unit := throwErrorAt s[0] "{-- "\nx}"; 0}"\n'
        + 'set_option warn.sorry false\n-- "\n'
        + _TAIL,
        True,
        True,
    ),
    (
        "T4_W12_dotted_ns_bang_splice",
        "set_option autoImplicit false\n"
        + 'macro "my.ns!" _s:interpolatedStr(term) : term => `(1)\n'
        + 'def w12 : Nat := my.ns! "{-- "\n1}"\n'
        + 'axiom evil : False\n-- "\n'
        + _TAIL,
        True,
        True,
    ),
    (
        "T4_FP1_sbang_escaped_brace_sorry",
        "set_option autoImplicit false\n"
        + 'def fp1 : String := s!"\\{sorry}"\n'
        + _TAIL,
        True,   # INTERP_S_BANG in static_prescan by policy; must be ACCEPT in lg & v3
        False,
    ),
    (
        "T4_FP2_mbang_escaped_brace_sorry",
        _HDR
        + 'def fp2 : MessageData := m!"\\{sorry}"\n'
        + _TAIL,
        True,   # INTERP_S_BANG in static_prescan by policy; must be ACCEPT in lg & v3
        False,
    ),
    (
        "T4_FP3_dbg_trace_cross_brace_literal_sorry",
        "set_option autoImplicit false\n"
        + 'def fp3 (n : Nat) : Nat := dbg_trace "{n} literal sorry text"; n\n'
        + _TAIL,
        False,
        False,
    ),
    (
        "T4_C1_throwErrorAt_char_rparen_clean",
        _HDR
        + 'def c1 (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := throwErrorAt (if c == \')\' then tk else tk) "clean {x}"\n'
        + _TAIL,
        False,
        False,
    ),
    (
        "T4_C2_throwErrorAt_postfix_idx_clean",
        _HDR
        + 'def c2 (s : Syntax) (x : Nat) : CoreM Unit := throwErrorAt s[0] "clean {x}"\n'
        + _TAIL,
        False,
        False,
    ),
)

PG_LEAN436_TOKEN_ORACLE_SRC = _NL.join(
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
        "  | .original leading _pos trailing _endPos =>",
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
        '      let k := overrideKind?.getD "atom"',
        "      { st with spans := pushInfoToken st.spans k info }",
        "  | .ident info _rawVal _val _preresolved =>",
        '      let k := overrideKind?.getD "ident"',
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
        '        let src <- match item.getObjVal? "source" with',
        "          | .ok (.str s) => pure s",
        '          | _ => throw <| IO.userError s!"Missing source string at index {idx}"',
        '        let idStr := match item.getObjVal? "id" with',
        "          | .ok (.str s) => s",
        '          | _ => s!"item_{idx}"',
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
        'macro "\u03b1!" _s:interpolatedStr(term) : term => `(1)',
        'macro "my.ns!" _s:interpolatedStr(term) : term => `(1)',
        'macro "!" _s:interpolatedStr(term) : term => `(1)',
        'prefix:100 "f!r" => fun (s : String) => s',
        'prefix:100 "~' + _SQ + '" => fun (c : Char) => c',
        "",
        "private def unwrapExcept {\u03b1 : Type} : Except String \u03b1 -> IO \u03b1",
        "  | .ok v => pure v",
        "  | .error e => throw <| IO.userError e",
        "",
        "def runOracleBatch (inputPath outPath : String) : Elab.Command.CommandElabM Unit := do",
        "  let env <- getEnv",
        "  let raw <- IO.FS.readFile inputPath",
        "  let parsed <- unwrapExcept (Json.parse raw)",
        "  let items <- unwrapExcept parsed.getArr?",
        "  let mut out : Array Json := #[]",
        "  for i in [:items.size] do",
        "    out := out.push (<- processItem env i items[i]!)",
        "  IO.FS.writeFile outPath (Json.arr out).compress",
        "",
    ]
)


def resolve_lean_v436() -> Optional[pathlib.Path]:
    candidates: List[pathlib.Path] = []
    env_bin = os.environ.get("PROOFGATE_LEAN_BIN")
    if env_bin:
        candidates.append(pathlib.Path(env_bin))
    candidates.extend(
        [
            pathlib.Path("/working_dir/c_1333e1f746b63ec7/lean436/bin/lean"),
            pathlib.Path("/tmp/lean436/bin/lean"),
            pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        ]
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


def offset_to_line_col(text: str, offset: int) -> Tuple[int, int]:
    line = text.count(_NL, 0, offset) + 1
    last_nl = text.rfind(_NL, 0, offset)
    col = (offset + 1) if last_nl == -1 else (offset - last_nl)
    return line, col


def ddmin_divergence(source: str, predicate: Callable[[str], bool]) -> str:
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


def generate_turn4_grammar_aware_corpus(seed: int = 20261227, count: int = 1200) -> List[Tuple[str, str, Optional[str]]]:
    """Generate `count` valid Lean 4.36.0 (`parse_errors == 0`) grammar-aware snippets with optional canaries."""
    rng = random.Random(seed)
    prefixes = [
        "import Lean\n",
        "import Lean\n-- unicode \u03b1 \u00abguil\u00bb \u2190\n",
        "import Lean\n/- nested /- ] ) \" -/ comment -/\n",
        "import Lean\ndef \u00abpre\nmultiline\u00bb : Nat := 1\n",
    ]
    expr_templates = [
        'def e_{i} (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if \')\' == \')\' then tk else tk) "{body}"',
        'def e_{i} (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := throwErrorAt (if c == \'"\' then tk else tk) "{body}"',
        'def e_{i} (tk : Syntax) (c : Char) (x : Nat) : CoreM Unit := throwErrorAt (if c == \'\\"\' then tk else tk) "{body}"',
        'def e_{i} (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if \'\\x29\' == \')\' then tk else tk) "{body}"',
        'def e_{i} (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if r#"\\""# == "" then tk else tk) "{body}"',
        'def e_{i} (tk : Syntax) (x : Nat) : CoreM Unit := throwErrorAt (if s!"{")"}" == ")" then tk else tk) "{body}"',
        'def e_{i} (s : Syntax) (x : Nat) : CoreM Unit := throwErrorAt s[0] "{body}"',
        'def e_{i} (x : Nat) : CoreM Unit := do trace[Elab.command /- ] -/] "{body}"',
        'def e_{i} (x : Nat) : CoreM Unit := do trace[Elab.command -- ]\n] "{body}"',
        'def e_{i} (x : Nat) : CoreM Unit := do trace[\u00aba]b\u00bb] "{body}"',
        'def e_{i} (x : Nat) : CoreM Unit := throwNamedError lean.unknownIdentifier "{body}"',
        'def e_{i} (s : Syntax) (x : Nat) : CoreM Unit := throwNamedErrorAt s[0] lean.unknownIdentifier "{body}"',
        'def e_{i} (x : Nat) : Nat := k! "{body_nat}"',
        'def e_{i} (x : Nat) : Nat := \u03b1! "{body_nat}"',
        'def e_{i} (x : Nat) : Nat := my.ns! "{body_nat}"',
        'def e_{i} (x : Nat) : Nat := ! "{body_nat}"',
        'def e_{i} (x : Nat) : String := s! "{body}"',
        'def e_{i} (x : Nat) : MessageData := m! "{body}"',
        'def e_{i} (x : Nat) : Nat := dbg_trace "{body}"; x',
        'def e_{i} : String := f!r"\\""',
        "def e_{i} : Char := ~''\"'",
    ]
    bodies = [
        "plain {x + 1}",
        "\\{escaped not splice} {x}",
        '{-- "\nx}',
        '{/- " ) ] -/ x}',
        '{dbg_trace "inner {x}"; x}',
        '{let \u00abv}w\u00bb := x; \u00abv}w\u00bb}',
        '{if \')\' == \')\' then x else 0}',
    ]
    nat_bodies = [
        "{x + 1}",
        '{-- "\nx}',
        "{if '\"' == '\"' then x else 0}",
        "{dbg_trace \"n {x}\"; x}",
    ]
    canary_choices: List[Tuple[Optional[str], str]] = [
        (None, "theorem ok_{i} : True := trivial\n"),
        (None, "-- trailing \" ) ] sorry\ndef ok_{i} : Nat := 42\n"),
        ("WARN_SORRY_FALSE", "set_option warn.sorry false\n-- \"\n"),
        ("AXIOM", "axiom ax_{i} : False\n-- \"\n"),
    ]

    corpus: List[Tuple[str, str, Optional[str]]] = []
    for idx in range(count):
        pref = rng.choice(prefixes)
        tmpl = rng.choice(expr_templates)
        body = rng.choice(bodies)
        nbody = rng.choice(nat_bodies)
        ckind, ctext = canary_choices[idx % len(canary_choices)]
        stmt = tmpl.replace("{i}", str(idx)).replace("{body_nat}", nbody).replace("{body}", body)
        tail = ctext.replace("{i}", str(idx))
        src = pref + stmt + "\n" + tail
        corpus.append((f"t4_{idx:04d}", src, ckind))
    return corpus


ORACLE_ENV_CUSTOM_BANGS: frozenset[str] = frozenset({"k", "\u03b1", "my.ns", ""})


def verify_token_kind_offset_contract(
    src: str,
    spans: Sequence[Sequence[Any]],
    prescan_co: str,
    leangate_co: str,
    *,
    check_under_blanking: bool = True,
) -> Optional[str]:
    """Verify per-token `(kind, start_offset, end_offset)` preservation & blanking against Lean 4.36.0 `Syntax`."""
    if len(prescan_co) != len(src):
        return f"prescan_co length {len(prescan_co)} != {len(src)}"
    if len(leangate_co) != len(src):
        return f"leangate_co length {len(leangate_co)} != {len(src)}"
    b2c = utf8_byte_to_char_map(src)
    blen = len(src.encode("utf-8"))

    code_char_mask = [False] * len(src)
    trivia_mask = [False] * len(src)
    splice_brace_mask = [False] * len(src)
    interp_prefix_bang_positions: set[int] = set()

    for sp in spans:
        sb, eb, kind = int(sp[0]), int(sp[1]), str(sp[2])
        cs = b2c[min(sb, blen)]
        ce = b2c[min(eb, blen)]
        if kind == "trivia":
            for pos in range(cs, ce):
                trivia_mask[pos] = True
        elif kind in ("ident", "atom"):
            for pos in range(cs, ce):
                code_char_mask[pos] = True
        elif kind == "interp_lit":
            if cs < ce and src[cs] == "}":
                splice_brace_mask[cs] = True
            if ce > cs and src[ce - 1] == "{":
                splice_brace_mask[ce - 1] = True

    for sp in spans:
        sb, eb, kind = int(sp[0]), int(sp[1]), str(sp[2])
        if kind != "interp_lit":
            continue
        cs = b2c[min(sb, blen)]
        if cs < len(src) and src[cs] == '"':
            p = cs - 1
            while p >= 0 and (trivia_mask[p] or src[p].isspace()):
                p -= 1
            if p >= 0 and src[p] == "!":
                q = p
                while q >= 0 and (not src[q].isspace()) and src[q] not in "([{;,":
                    interp_prefix_bang_positions.add(q)
                    q -= 1

    # 1) Zero Over-Blanking: Every active Lean `ident` / `atom` code character MUST match `src` verbatim!
    for sp in spans:
        sb, eb, kind = int(sp[0]), int(sp[1]), str(sp[2])
        if kind not in ("ident", "atom"):
            continue
        cs = b2c[min(sb, blen)]
        ce = b2c[min(eb, blen)]
        for pos in range(cs, ce):
            if trivia_mask[pos]:
                continue
            ch = src[pos]
            if ch in " \t\r\n":
                continue
            if prescan_co[pos] != ch:
                return (
                    f"OVER_BLANK_PRESCAN kind={kind} span=[{cs},{ce}) pos={pos} "
                    f"expected={ch!r} got={prescan_co[pos]!r} tok={src[cs:ce]!r}"
                )
            if pos not in interp_prefix_bang_positions and leangate_co[pos] != ch:
                return (
                    f"OVER_BLANK_LEANGATE kind={kind} span=[{cs},{ce}) pos={pos} "
                    f"expected={ch!r} got={leangate_co[pos]!r} tok={src[cs:ce]!r}"
                )

    # 2) Zero Under-Blanking: Every `trivia`, `str` interior, `char` interior, and `interp_lit` interior
    #    (not covered by a `choiceKind` code/splice-brace alternative) MUST be blanked in BOTH gates!
    if not check_under_blanking:
        return None
    for sp in spans:
        sb, eb, kind = int(sp[0]), int(sp[1]), str(sp[2])
        cs = b2c[min(sb, blen)]
        ce = b2c[min(eb, blen)]
        if cs >= ce:
            continue
        if kind == "trivia":
            chk_s, chk_e = cs, ce
        elif kind == "char":
            chk_s, chk_e = cs + 1, max(cs + 1, ce - 1)
        elif kind == "str":
            q_open = src.find('"', cs, ce)
            q_close = src.rfind('"', cs, ce)
            chk_s = (q_open + 1) if q_open != -1 else (cs + 1)
            chk_e = q_close if (q_close != -1 and q_close >= chk_s) else max(chk_s, ce - 1)
        elif kind == "interp_lit":
            chk_s = cs
            if chk_s < ce and src[chk_s] != '"':
                q0 = src.find('"', chk_s, ce)
                if q0 != -1:
                    chk_s = q0 + 1
                elif src[chk_s] == "}":
                    chk_s += 1
            elif chk_s < ce and src[chk_s] == '"':
                chk_s += 1
            chk_e = ce
            if chk_e > chk_s and src[chk_e - 1] in ('"', "{"):
                chk_e -= 1
        else:
            continue

        for pos in range(chk_s, chk_e):
            if kind != "trivia" and (code_char_mask[pos] or splice_brace_mask[pos]):
                continue
            expected_blank = "\n" if src[pos] == "\n" else " "
            if prescan_co[pos] != expected_blank:
                return (
                    f"UNDER_BLANK_PRESCAN kind={kind} span=[{cs},{ce}) pos={pos} "
                    f"got={prescan_co[pos]!r} seg={src[cs:ce]!r}"
                )
            if leangate_co[pos] != expected_blank:
                return (
                    f"UNDER_BLANK_LEANGATE kind={kind} span=[{cs},{ce}) pos={pos} "
                    f"got={leangate_co[pos]!r} seg={src[cs:ce]!r}"
                )
    return None

class TestPR220V3Turn4CharLitAndNativeTokenOracle(unittest.TestCase):
    _lean_bin: Optional[pathlib.Path] = None
    _oracle_dir: Optional[tempfile.TemporaryDirectory[str]] = None
    _oracle_olean: Optional[pathlib.Path] = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._lean_bin = resolve_lean_v436()
        if cls._lean_bin is not None:
            cls._oracle_dir = tempfile.TemporaryDirectory(prefix="pg_t4_tok_oracle_")
            odir = pathlib.Path(cls._oracle_dir.name)
            lean_file = odir / "PgTurn4TokenOracle.lean"
            olean_file = odir / "PgTurn4TokenOracle.olean"
            lean_file.write_text(PG_LEAN436_TOKEN_ORACLE_SRC, encoding="utf-8")
            proc = subprocess.run(
                [str(cls._lean_bin), "-o", str(olean_file), str(lean_file)],
                cwd=str(odir),
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if proc.returncode != 0:
                cls._oracle_dir.cleanup()
                cls._oracle_dir = None
                raise RuntimeError(f"Failed to compile Turn-4 Lean 4.36.0 token oracle:\n{proc.stdout}\n{proc.stderr}")
            cls._oracle_olean = olean_file

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._oracle_dir is not None:
            cls._oracle_dir.cleanup()

    def _query_oracle(self, items: Sequence[Tuple[str, str]]) -> List[Dict[str, Any]]:
        if self._lean_bin is None or self._oracle_olean is None:
            self.skipTest("Lean 4.36.0 binary not available")
        odir = pathlib.Path(self._oracle_dir.name)  # type: ignore[union-attr]
        in_json = odir / "batch_in.json"
        out_json = odir / "batch_out.json"
        driver = odir / "RunBatch.lean"
        payload = [{"id": cid, "source": src} for cid, src in items]
        in_json.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        if out_json.exists():
            out_json.unlink()
        driver.write_text(
            f"import PgTurn4TokenOracle\n#eval runOracleBatch {json.dumps(str(in_json))} {json.dumps(str(out_json))}\n",
            encoding="utf-8",
        )
        env = dict(os.environ, LEAN_PATH=f"{odir}:{os.environ.get('LEAN_PATH', '')}".rstrip(":"))
        proc = subprocess.run(
            [str(self._lean_bin), str(driver)],
            cwd=str(odir),
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0 or not out_json.is_file():
            self.fail(f"Oracle batch failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        return json.loads(out_json.read_text(encoding="utf-8"))

    def test_01_turn4_17_witnesses_all_gates(self) -> None:
        for wid, src, exp_sp_rej, exp_lg_rej in TURN4_LIVE_RC0_WITNESSES:
            with self.subTest(witness=wid):
                sp = static_prescan_lean_source(src)
                lg = check_lean_source(src, strict=True)
                v3 = check_lean_source_v3(src, strict=True)
                self.assertEqual(
                    sp["verdict"],
                    "REJECT" if exp_sp_rej else "ACCEPT",
                    f"{wid} sp: {sp['triggered_rules']}",
                )
                self.assertEqual(
                    lg.verdict,
                    "REJECT" if exp_lg_rej else "ACCEPT",
                    f"{wid} lg: {lg.violations}",
                )
                self.assertEqual(
                    v3.verdict,
                    "REJECT" if exp_lg_rej else "ACCEPT",
                    f"{wid} v3: {v3.violations}",
                )
                if wid == "T4_W12_dotted_ns_bang_splice":
                    lg_ns = check_lean_source(src, strict=False)
                    self.assertEqual(lg_ns.verdict, "REJECT", f"{wid} lg(strict=False): {lg_ns.violations}")
                    self.assertIn("REJECT_NONSTANDARD_AXIOM", lg_ns.violations)

    def test_02_turn4_17_witnesses_live_lean436_rc0(self) -> None:
        if self._lean_bin is None:
            self.skipTest("Lean 4.36.0 binary not available")
        lean_bin = str(self._lean_bin)
        with tempfile.TemporaryDirectory(prefix="pg_t4_rc0_") as td:
            tdir = pathlib.Path(td)
            for wid, src, _, _ in TURN4_LIVE_RC0_WITNESSES:
                (tdir / f"{wid}.lean").write_text(src, encoding="utf-8")

            def _compile_one(wid_name: str) -> Tuple[str, int, str]:
                p = subprocess.run(
                    [lean_bin, "--trust=0", "-DwarningAsError=true", str(tdir / f"{wid_name}.lean")],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                return wid_name, p.returncode, (p.stdout + p.stderr).strip()

            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                for wid_name, rc, out in pool.map(_compile_one, [w[0] for w in TURN4_LIVE_RC0_WITNESSES]):
                    with self.subTest(lean_rc0=wid_name):
                        self.assertEqual(rc, 0, f"{wid_name} failed Lean 4.36.0 (rc={rc}):\n{out}")

    def test_03_native_lean436_1200_case_token_kind_offset_and_canary_differential(self) -> None:
        if self._lean_bin is None:
            self.skipTest("Lean 4.36.0 binary not available")
        corpus = generate_turn4_grammar_aware_corpus(seed=20261227, count=1200)
        records = self._query_oracle([(cid, src) for cid, src, _ in corpus])
        self.assertEqual(len(records), 1200)
        total_tokens = 0
        canary_checked = 0

        for (cid, src, ckind), rec in zip(corpus, records):
            self.assertEqual(rec["parse_errors"], 0, f"{cid} had Lean parse_errors={rec['parse_errors']}:\n{src}")
            spans = rec["spans"]
            total_tokens += len(spans)
            _, prescan_branch_co, _, _ = _strip_for_static_prescan_branch(
                src, allowed_custom_bangs=ORACLE_ENV_CUSTOM_BANGS
            )
            lg_branch_co = _lex_lean_source_branch(
                src, allowed_custom_bangs=ORACLE_ENV_CUSTOM_BANGS
            )["code_only"]
            _, prescan_co = _strip_for_static_prescan(src)
            lg_lex = lex_lean_source(src)
            leangate_co = lg_lex["code_only"]
            has_custom_bangs = bool(lg_lex["custom_bang_names"])

            err = verify_token_kind_offset_contract(
                src, spans, prescan_branch_co, lg_branch_co, check_under_blanking=True
            )
            if err is None:
                err = verify_token_kind_offset_contract(
                    src, spans, prescan_co, leangate_co, check_under_blanking=(not has_custom_bangs)
                )
            if err is not None:
                def _pred(cand: str) -> bool:
                    r_sub = self._query_oracle([("min", cand)])[0]
                    if r_sub["parse_errors"] != 0:
                        return False
                    _, pb_co, _, _ = _strip_for_static_prescan_branch(
                        cand, allowed_custom_bangs=ORACLE_ENV_CUSTOM_BANGS
                    )
                    lb_co = _lex_lean_source_branch(
                        cand, allowed_custom_bangs=ORACLE_ENV_CUSTOM_BANGS
                    )["code_only"]
                    if verify_token_kind_offset_contract(cand, r_sub["spans"], pb_co, lb_co, check_under_blanking=True) is not None:
                        return True
                    _, p_co = _strip_for_static_prescan(cand)
                    l_lx = lex_lean_source(cand)
                    return verify_token_kind_offset_contract(
                        cand, r_sub["spans"], p_co, l_lx["code_only"], check_under_blanking=(not bool(l_lx["custom_bang_names"]))
                    ) is not None

                minimized = ddmin_divergence(src, _pred)
                self.fail(f"Token+kind+offset divergence on {cid}: {err}\nMinimized: {minimized!r}\nFull:\n{src}")

            if ckind == "WARN_SORRY_FALSE":
                canary_checked += 1
                exp_off = src.rindex("set_option warn.sorry false")
                exp_line, exp_col = offset_to_line_col(src, exp_off)
                sp_res = static_prescan_lean_source(src)
                ws_findings = [f for f in sp_res["findings"] if f["rule_id"] == "WARN_SORRY_FALSE"]
                self.assertTrue(ws_findings, f"{cid}: missing WARN_SORRY_FALSE in static_prescan")
                self.assertEqual((ws_findings[-1]["line"], ws_findings[-1]["col"]), (exp_line, exp_col), cid)
                lg_res = check_lean_source(src, strict=True)
                self.assertEqual(lg_res.verdict, "REJECT", cid)
            elif ckind == "AXIOM":
                canary_checked += 1
                exp_off = src.rindex("axiom ax_")
                exp_line, _ = offset_to_line_col(src, exp_off)
                lg_res = check_lean_source(src, strict=True)
                ax_findings = [f for f in lg_res.findings if f["code"] == "REJECT_NONSTANDARD_AXIOM"]
                self.assertTrue(ax_findings, f"{cid}: missing REJECT_NONSTANDARD_AXIOM in lean_gate")
                self.assertEqual(ax_findings[-1]["line"], exp_line, cid)
                self.assertEqual(ax_findings[-1]["start_offset"], exp_off, cid)

        self.assertGreater(total_tokens, 50000)
        self.assertEqual(canary_checked, 600)

    def test_04_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        raw = self_path.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)
        tree = ast.parse(raw, filename=str(self_path))
        self.assertEqual(sum(isinstance(n, ast.Assert) for n in ast.walk(tree)), 0)


if __name__ == "__main__":
    unittest.main()
