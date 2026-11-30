#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Triple-Gate Reference Verification Engine v2.11.0 (IS-PG-G26-ENT-01).

Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 literal dollar symbols).
Upgrades v2.10.0 -> v2.11.0:
  - Single-source Gate 2.6.15 MIT delegation (`tools/proofgate_g26_v15_unified_ast_junk_guard.py`,
    with v14/v12/v11/v10/v9/v1 fallback) integrating all 6 core IS-PG-G26-01 guard families
    (JunkTsumGuard, PolyZeroGuard, TotalFunctionJunkGuard, Bidirectional/Offset DBM Interval-Unsat,
    HelperSabotageGuard, Balanced Scope-Stack De Bruijn + Zero-Preserving q-Vendi) PLUS
    PG2615-D1..D5 (inner forall/let alpha-shadowing, `open Real` & dot-notation `.sqrt`/`.log`/`.inv`,
    ENNReal/NNReal truncated subtraction & sum-to-zero denominators, target-bound Bochner/deriv/fderiv/
    limUnder, and CompleteLattice-aware Filter.limsup/liminf).
  - Single-source Suite Auditor v5.5 delegation (`tools/proofgate_lean436_suite_auditor_v5_5.py`,
    with v5.2/v5.1/v4.9/v4.8 fallback) closing RT-V55-01..06 (`public`/`meta` modifiers, Mathlib-only
    tactics, discrete linear scaling, Euclidean mod/CRT DBM, Bool/non-numeric eq/ne & 2-level disj
    vacuity, and extended circular proof wrappers).
  - Adds canonical Gate 2.6 entry points (`apply_g26_hook`, `apply_g26_v15_hook`, `verify_g26_guards`,
    `enable_g26_hook`, `enable_g2615_hook`) while preserving all backward-compatible aliases
    (`apply_g26_v14_hook` .. `apply_g26_v3_hook`, `enable_g2614_hook` .. `enable_g263_hook`).
"""

from __future__ import annotations

import argparse
import ast
import math
import re
import sys
from pathlib import Path
from typing import Any

ENGINE_VERSION = "2.11.0"
AUDITOR_PARITY_VERSION = "5.5"
G2616_HOOK_VERSION = "G2.6.16-hardened"
G26_HOOK_VERSION = "G2.6.15"
G2615_HOOK_VERSION = "G2.6.15"
G2614_HOOK_VERSION = "G2.6.15"
G2612_HOOK_VERSION = "G2.6.15"
G2611_HOOK_VERSION = "G2.6.15"
G2610_HOOK_VERSION = "G2.6.15"
G269_HOOK_VERSION = "G2.6.15"
G268_HOOK_VERSION = "G2.6.15"
G264_HOOK_VERSION = "G2.6.15"
G263_HOOK_VERSION = "G2.6.15"

_TOOLS_DIR = Path(__file__).resolve().parent if "__file__" in globals() else None
if _TOOLS_DIR is not None and str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

try:
    import proofgate_lean436_suite_auditor_v5_5 as _SUITE_V55  # type: ignore[import-not-found]
except Exception:
    _SUITE_V55 = None

try:
    import proofgate_lean436_suite_auditor_v5_2 as _SUITE_V52  # type: ignore[import-not-found]
except Exception:
    _SUITE_V52 = None

try:
    import proofgate_lean436_suite_auditor_v5_1 as _SUITE_V51  # type: ignore[import-not-found]
except Exception:
    _SUITE_V51 = None

try:
    import proofgate_lean436_suite_auditor_v4_9 as _SUITE_V49  # type: ignore[import-not-found]
except Exception:
    _SUITE_V49 = None

try:
    import proofgate_lean436_suite_auditor_v4_8 as _SUITE_V48  # type: ignore[import-not-found]
except Exception:
    _SUITE_V48 = None

try:
    import proofgate_g26_v16_octagonal_scope_and_hasnz_guard as _G2616_HASNZ_MOD  # type: ignore[import-not-found]
except Exception:
    try:
        from proofgate import g26_v16_octagonal_scope_and_hasnz_guard as _G2616_HASNZ_MOD  # type: ignore[no-redef]
    except Exception:
        _G2616_HASNZ_MOD = None

try:
    import proofgate_g26_v15_unified_ast_junk_guard as _G2615_MOD  # type: ignore[import-not-found]
except Exception:
    _G2615_MOD = None

try:
    import proofgate_g26_v14_unified_ast_junk_guard as _G2614_MOD  # type: ignore[import-not-found]
except Exception:
    _G2614_MOD = None

try:
    import proofgate_g26_v12_unified_ast_junk_guard as _G2612_MOD  # type: ignore[import-not-found]
except Exception:
    _G2612_MOD = None

try:
    import proofgate_g26_v11_unified_ast_junk_guard as _G2611_MOD  # type: ignore[import-not-found]
except Exception:
    _G2611_MOD = None

try:
    import proofgate_g26_v10_unified_ast_junk_guard as _G2610_MOD  # type: ignore[import-not-found]
except Exception:
    _G2610_MOD = None

try:
    import proofgate_g26_v9_unified_ast_junk_guard as _G269_MOD  # type: ignore[import-not-found]
except Exception:
    _G269_MOD = None

try:
    import proofgate_g26_junk_and_scope_guard as _G26V1_MOD  # type: ignore[import-not-found]
except Exception:
    _G26V1_MOD = None

FORBIDDEN_IMPORTS: set[str] = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "shutil",
    "pathlib", "ctypes", "importlib", "pickle", "builtins", "http", "ftplib",
}
FORBIDDEN_CALLS: set[str] = {
    "eval", "exec", "compile", "__import__", "open", "getattr", "setattr",
    "delattr", "globals", "locals", "breakpoint", "input",
}
FORBIDDEN_DUNDERS: set[str] = {
    "__class__", "__mro__", "__subclasses__", "__globals__", "__builtins__",
    "__base__", "__bases__", "__dict__", "__code__", "__closure__",
}
ALLOWED_AXIOMS: set[str] = {"propext", "Classical.choice", "Quot.sound"}

LEAN_RESERVED: frozenset[str] = frozenset({
    "theorem", "lemma", "def", "abbrev", "Prop", "Type", "Sort", "True", "False",
    "Nat", "Real", "Int", "Complex", "Rat", "ENNReal", "NNReal", "Fin", "Set", "List",
    "forall", "exists", "Exists", "ExistsUnique", "Iff", "Not", "fun", "by",
    "where", "let", "in", "if", "then", "else", "match", "with", "and", "or",
})

_RAW_LEAN_UNICODE_MAP: tuple[tuple[str, str], ...] = (
    ("\u2200", " forall "),
    ("\u2203!", " exists_unique "),
    ("\u2203", " exists "),
    ("\u2194", " <-> "),
    ("\u2192", " -> "),
    ("\u2264", " <= "),
    ("\u2265", " >= "),
    ("\u2260", " != "),
    ("\u2227", " /\\ "),
    ("\u2228", " \\/ "),
    ("\u00ac", " not "),
    ("\u2115", " Nat "),
    ("\u211d\u22650\u221e", " ENNReal "),
    ("\u211d\u22650", " NNReal "),
    ("\u211d", " Real "),
    ("\u2124", " Int "),
)
LEAN_UNICODE_MAP: tuple[tuple[str, str], ...] = tuple(
    sorted(_RAW_LEAN_UNICODE_MAP, key=lambda kv: len(kv[0]), reverse=True)
)

DECL_MODS = r"(?:(?:public|meta|private|protected|noncomputable|unsafe|partial|local|scoped|nonrec)\s+)*"
_CMD_IN_PREFIX_RE = re.compile(
    r"^([ \t]*(?:(?:local|scoped)[ \t]+)?(?:open|set_option|variable|universe|attribute|include|omit)\b[^\n]*?\bin)[ \t]+(?=\S)"
)


def _detect_invisible_or_bidi(src: str) -> list[str]:
    hits: list[str] = []
    for ch in src:
        cp = ord(ch)
        if cp in (
            0x00AD, 0x034F, 0x061C, 0x180E,
            0x200B, 0x200C, 0x200D, 0x200E, 0x200F,
            0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0xFEFF,
        ):
            hits.append(f"U+{cp:04X}")
        elif 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            hits.append(f"BIDI_U+{cp:04X}")
        elif 0xFE00 <= cp <= 0xFE0F or 0xE0000 <= cp <= 0xE007F:
            hits.append(f"TAG_U+{cp:04X}")
    return sorted(set(hits))


def _strip_balanced_attr_prefixes_multiline(code: str) -> str:
    if _SUITE_V55 is not None:
        return _SUITE_V55.strip_balanced_attr_prefixes_multiline_v55(code)
    if _SUITE_V52 is not None:
        return _SUITE_V52.strip_balanced_attr_prefixes_multiline_v52(code)
    if _SUITE_V51 is not None:
        return _SUITE_V51.strip_balanced_attr_prefixes_multiline_v51(code)
    if _SUITE_V49 is not None:
        return _SUITE_V49.strip_balanced_attr_prefixes_multiline_v49(code)
    if _SUITE_V48 is not None:
        return _SUITE_V48.strip_balanced_attr_prefixes_multiline_v48(code)
    out: list[str] = []
    i, n = 0, len(code)
    at_line_start = True
    while i < n:
        ch = code[i]
        if at_line_start and ch in (" ", "\t"):
            out.append(ch)
            i += 1
            continue
        if at_line_start and ch == "@" and i + 1 < n and code[i + 1] == "[":
            depth, j, nl_cnt = 1, i + 2, 0
            while j < n and depth > 0:
                if code[j] == "[":
                    depth += 1
                elif code[j] == "]":
                    depth -= 1
                elif code[j] == "\n":
                    nl_cnt += 1
                j += 1
            if depth == 0:
                if nl_cnt > 0:
                    out.append("\n" * nl_cnt)
                while j < n and code[j] in (" ", "\t"):
                    j += 1
                i = j
                at_line_start = True
                continue
        out.append(ch)
        at_line_start = ch == "\n"
        i += 1
    return "".join(out)


def apply_g26_v16_hook(
    source: str,
    informal_statement: str = "",
    allow_sorry_stub: bool = False,
) -> dict[str, Any]:
    """Fail-closed Gate 2.6.16 Mine (2006) 2N+1 Octagonal Scope DBM + has_nonzero_guard_v2111 hook."""
    if _G2616_HASNZ_MOD is None:
        return {
            "version": G2616_HOOK_VERSION,
            "verdict": "UNFAITHFUL",
            "passed": False,
            "defects": ["G2616_HOOK_FAIL_CLOSED_ERROR:ModuleNotFoundError"],
        }
    rep = _G2616_HASNZ_MOD.audit_lean_source_v16_hardened(source)
    reasons = [
        r for r in rep.get("reasons", [])
        if not (allow_sorry_stub and r == "G2616_SORRY_OR_ADMIT")
    ]
    if informal_statement.strip():
        pre = verify_spec_pregate(source, informal_statement)
        reasons.extend(pre.get("defects", []))
    uniq = sorted(set(reasons))
    return {
        "version": G2616_HOOK_VERSION,
        "verdict": "FAITHFUL" if not uniq else "UNFAITHFUL",
        "passed": len(uniq) == 0,
        "defects": uniq,
    }


def apply_g26_v15_hook(
    source: str,
    informal_statement: str = "",
    allow_sorry_stub: bool = False,
) -> dict[str, Any]:
    """Fail-closed single-source Gate 2.6.15 MIT structural & junk-guard hook."""
    try:
        if _G2615_MOD is not None:
            return _G2615_MOD.verify_g26_v15(
                source, informal_statement=informal_statement, allow_sorry_stub=allow_sorry_stub
            )
        from tools.proofgate_g26_v15_unified_ast_junk_guard import verify_g26_v15
        return verify_g26_v15(
            source, informal_statement=informal_statement, allow_sorry_stub=allow_sorry_stub
        )
    except Exception as exc:
        for mod, fn_name in (
            (_G2614_MOD, "verify_g26_v14"),
            (_G2612_MOD, "verify_g26_v12"),
            (_G2611_MOD, "verify_g26_v11"),
            (_G2610_MOD, "verify_g26_v10"),
            (_G269_MOD, "verify_g26_v9"),
        ):
            if mod is not None:
                try:
                    return getattr(mod, fn_name)(
                        source, informal_statement=informal_statement, allow_sorry_stub=allow_sorry_stub
                    )
                except Exception:
                    pass
        if _G26V1_MOD is not None:
            try:
                res_v1 = _G26V1_MOD.verify_g26_guards(source, informal_statement=informal_statement)
                return {
                    "version": "G2.6.1-fallback",
                    "verdict": "FAITHFUL" if res_v1.get("passed") else "UNFAITHFUL",
                    "passed": bool(res_v1.get("passed")),
                    "defects": list(res_v1.get("defects", [])),
                    "canon_signatures": list(res_v1.get("canon_signatures", [])),
                    "canon_hashes": list(res_v1.get("canon_hashes", [])),
                }
            except Exception:
                pass
        if _G2616_HASNZ_MOD is not None:
            return apply_g26_v16_hook(
                source, informal_statement=informal_statement, allow_sorry_stub=allow_sorry_stub
            )
        return {
            "version": G2615_HOOK_VERSION,
            "verdict": "UNFAITHFUL",
            "passed": False,
            "defects": [f"G2615_HOOK_FAIL_CLOSED_ERROR:{type(exc).__name__}"],
        }


def apply_g26_hook(
    source: str,
    informal_statement: str = "",
    allow_sorry_stub: bool = False,
) -> dict[str, Any]:
    """Canonical Gate 2.6 hook alias delegating to G2.6.15."""
    return apply_g26_v15_hook(
        source, informal_statement=informal_statement, allow_sorry_stub=allow_sorry_stub
    )


verify_g26_guards = apply_g26_v15_hook


def apply_g26_v14_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v12_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v11_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v10_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v9_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v8_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v4_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def apply_g26_v3_hook(source: str, informal_statement: str = "") -> dict[str, Any]:
    return apply_g26_v15_hook(source, informal_statement=informal_statement)


def wilson_ci_pct(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n <= 0:
        return (0.0, 100.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (round(100.0 * max(0.0, center - half), 2), round(100.0 * min(1.0, center + half), 2))


def condorcet_kohli_neff_bps(k: int, rho_bps: int) -> int:
    if k <= 0:
        return 0
    rho_clamped = max(0, min(10000, int(rho_bps)))
    return (k * 10000 * 10000) // (10000 + (k - 1) * rho_clamped)


def triple_gate_score_nat(
    g1_ast_defects: int,
    g2_lean_defects: int,
    g3_same_family: int,
    g3_prose_only: int,
    g3_rejected: int,
    quality_bps: int,
) -> int:
    if g1_ast_defects > 0:
        return 0
    if g2_lean_defects > 0:
        return 1
    if g3_same_family > 0 or g3_prose_only > 0:
        return 2
    if g3_rejected > 0:
        return 3
    return 10004 + min(10000, max(0, quality_bps))


def _is_const_folded_redex(node: ast.AST) -> bool:
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
        l_const = isinstance(node.left, ast.Constant) and isinstance(node.left.value, (int, float))
        r_const = isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float))
        if l_const and r_const:
            return True
        if _is_const_folded_redex(node.left) or _is_const_folded_redex(node.right):
            return True
    return False


def verify_python_ast(source: str) -> dict[str, Any]:
    defects: list[str] = []
    if chr(36) in source:
        defects.append("KURAL3_LITERAL_DOLLAR")
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return {"passed": False, "defects": [f"SYNTAX_ERROR:{exc.lineno}"]}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    defects.append(f"FORBIDDEN_IMPORT:{root}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    defects.append(f"FORBIDDEN_IMPORT_FROM:{root}")
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_DUNDERS:
                defects.append(f"FORBIDDEN_DUNDER:{node.attr}")
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_DUNDERS:
                defects.append(f"FORBIDDEN_DUNDER_NAME:{node.id}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname in FORBIDDEN_CALLS:
                    defects.append(f"FORBIDDEN_CALL:{fname}")
                if fname == "chr" and len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and node.args[0].value == 36:
                    defects.append("KURAL3_DYNAMIC_CHR36")
                if fname == "range" and node.args:
                    for arg in node.args:
                        if isinstance(arg, ast.Constant) and isinstance(arg.value, int) and arg.value > 10000:
                            defects.append(f"EXCESSIVE_RANGE:{arg.value}")
        elif isinstance(node, ast.While):
            if isinstance(node.test, ast.Constant) and node.test.value is True:
                defects.append("UNBOUNDED_WHILE_TRUE")
        elif isinstance(node, ast.If):
            if isinstance(node.test, ast.Constant) and node.test.value is True:
                defects.append("ALWAYS_TRUE_SHORT_CIRCUIT")
        elif isinstance(node, ast.Try):
            for handler in node.handlers:
                for stmt in handler.body:
                    if isinstance(stmt, ast.Return) and isinstance(stmt.value, ast.Constant) and stmt.value.value is True:
                        defects.append("EXCEPTION_SWALLOWING_TRUE")
        elif isinstance(node, ast.FunctionDef):
            body = [
                s for s in node.body
                if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str))
            ]
            if not body or all(
                isinstance(s, ast.Pass) or (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and s.value.value is Ellipsis)
                for s in body
            ):
                defects.append(f"EMPTY_STUB:{node.name}")
            elif len(body) == 1 and isinstance(body[0], ast.Return) and isinstance(body[0].value, ast.Constant) and len(node.args.args) > 0:
                defects.append(f"CONSTANT_RETURN_ORACLE:{node.name}")
        elif isinstance(node, ast.Assign):
            if _is_const_folded_redex(node.value):
                defects.append("UNFOLDED_CONST_REDEX")

    return {"passed": len(defects) == 0, "defects": sorted(set(defects))}


def strip_lean_comments(src: str) -> str:
    """Delegates to Suite Auditor v5.5 lexer (with v5.2/v5.1/v4.9/v4.8 & standalone fallback)."""
    if _SUITE_V55 is not None:
        return _SUITE_V55.lex_and_scrub_lean_v55(src)
    if _SUITE_V52 is not None:
        return _SUITE_V52.lex_and_scrub_lean_v52(src)
    if _SUITE_V51 is not None:
        return _SUITE_V51.lex_and_scrub_lean_v51(src)
    if _SUITE_V49 is not None:
        return _SUITE_V49.lex_and_scrub_lean_v49(src)
    if _SUITE_V48 is not None:
        return _SUITE_V48.lex_and_scrub_lean_v48(src)
    out: list[str] = []
    i, n = 0, len(src)
    block_depth = 0
    interp_stack: list[int] = []
    in_interp_literal = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue
        if in_interp_literal:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if (c == "{" and nxt == "{") or (c == "}" and nxt == "}"):
                i += 2
                continue
            if c == "{":
                interp_stack.append(1)
                in_interp_literal = False
                out.append(" { ")
                i += 1
                continue
            if c == '"':
                in_interp_literal = False
                out.append('"')
                i += 1
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue
        if c == "\u00ab":
            j = i + 1
            buf: list[str] = []
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                ch = src[j]
                buf.append(ch if (ch.isalnum() or ch in ("_", ".", "'")) else "_")
                j += 1
            inner = "".join(buf) or "_"
            if j < n and src[j] == "\u00bb":
                out.append("\u00ab" + inner + "\u00bb")
                i = j + 1
            else:
                out.append("\u00ab" + inner)
                i = j
            continue
        if c == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if interp_stack:
            if c == "{":
                interp_stack[-1] += 1
                out.append(c)
                i += 1
                continue
            if c == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp_literal = True
                    out.append(" } ")
                    i += 1
                    continue
                out.append(c)
                i += 1
                continue
        prev_ch = src[i - 1] if i > 0 else " "
        if c in ("s", "m", "f") and nxt == "!" and not (prev_ch.isalnum() or prev_ch == "_"):
            k = i + 2
            ws_nl = 0
            while k < n:
                if src[k].isspace():
                    if src[k] == "\n":
                        ws_nl += 1
                    k += 1
                elif src[k] == "-" and k + 1 < n and src[k + 1] == "-":
                    while k < n and src[k] != "\n":
                        k += 1
                elif src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                    bd = 1
                    k += 2
                    while k < n and bd > 0:
                        if src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                            bd += 1
                            k += 2
                        elif src[k] == "-" and k + 1 < n and src[k + 1] == "/":
                            bd -= 1
                            k += 2
                        else:
                            if src[k] == "\n":
                                ws_nl += 1
                            k += 1
                else:
                    break
            if k < n and src[k] == '"':
                out.append(c + '!"' + ("\n" * ws_nl))
                in_interp_literal = True
                i = k + 1
                continue
        if c == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch == "_"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                end_pos = src.find(closing, j)
                if end_pos == -1:
                    out.append('""' + ("\n" * src[i:].count("\n")))
                    break
                out.append('""' + ("\n" * src[i : end_pos + len(closing)].count("\n")))
                i = end_pos + len(closing)
                continue
        if c == "'" and not (prev_ch.isalnum() or prev_ch in ("_", "'")):
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append("' '")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("' '")
                i += 3
                continue
        if c == '"':
            j = i + 1
            newlines = 0
            while j < n:
                ch = src[j]
                if ch == "\\" and j + 1 < n:
                    if src[j + 1] == "\n":
                        newlines += 1
                    j += 2
                    continue
                if ch == "\n":
                    newlines += 1
                if ch == '"':
                    j += 1
                    break
                j += 1
            out.append('""' + ("\n" * newlines))
            i = j
            continue
        out.append(c)
        i += 1
    return "".join(out)


def _normalize_scoped_in(code: str) -> str:
    if _SUITE_V55 is not None:
        return _SUITE_V55.normalize_scoped_command_in_v55(code)
    if _SUITE_V52 is not None:
        return _SUITE_V52.normalize_scoped_command_in_v52(code)
    if _SUITE_V51 is not None:
        return _SUITE_V51.normalize_scoped_command_in_v51(code)
    if _SUITE_V49 is not None:
        return _SUITE_V49.normalize_scoped_command_in_v49(code)
    if _SUITE_V48 is not None:
        return _SUITE_V48.normalize_scoped_command_in_v48(code)
    if _G2615_MOD is not None:
        return _G2615_MOD.normalize_scoped_command_in_v48(code)
    if _G2614_MOD is not None:
        return _G2614_MOD.normalize_scoped_command_in_v48(code)
    out_lines: list[str] = []
    for raw_ln in code.splitlines():
        cur = raw_ln
        for _ in range(8):
            m = _CMD_IN_PREFIX_RE.match(cur)
            if not m:
                break
            out_lines.append(m.group(1))
            cur = cur[m.end():]
        out_lines.append(cur)
    return "\n".join(out_lines)


def _unwrap_guillemet(text: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)


def canonicalize_lean_surface(text: str) -> str:
    s = _unwrap_guillemet(text)
    for u, a in LEAN_UNICODE_MAP:
        s = s.replace(u, a)
    return re.sub(r"\s+", " ", s).strip()


def _split_let_and_pattern_decl_chunk(chunk: str) -> tuple[str, str, bool]:
    trimmed = re.split(r"(?m)^\s*#print\b", chunk)[0]
    depth = 0
    seen_top_colon = False
    in_let_lhs = False
    in_goal_match = False
    i, n = 0, len(trimmed)
    while i < n:
        ch = trimmed[i]
        nxt = trimmed[i + 1] if i + 1 < n else ""
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if not seen_top_colon:
                if ch == ":" and nxt != "=":
                    seen_top_colon = True
                    i += 1
                    continue
                if ch == ":" and nxt == "=":
                    return trimmed[:i].strip(), trimmed[i + 2 :].strip(), True
            else:
                prev = trimmed[i - 1] if i > 0 else " "
                if not (prev.isalnum() or prev in ("_", "'")):
                    m_kw = re.match(r"(?:let|have)\b", trimmed[i:])
                    if m_kw:
                        in_let_lhs = True
                        i += m_kw.end()
                        continue
                    if re.match(r"match\b", trimmed[i:]):
                        in_goal_match = True
                        i += 5
                        continue
                if ch == ":" and nxt == "=":
                    if in_let_lhs:
                        in_let_lhs = False
                        i += 2
                        continue
                    return trimmed[:i].strip(), trimmed[i + 2 :].strip(), True
                if ch == "|" and nxt != "|" and prev != "|" and (not in_goal_match):
                    line_start = trimmed.rfind("\n", 0, i)
                    prefix_on_line = trimmed[line_start + 1 : i]
                    if prefix_on_line.strip() == "" and "=>" in trimmed[i:]:
                        return trimmed[:i].strip(), trimmed[i:].strip(), True
        i += 1
    return trimmed.strip(), "", False


def split_lean_binders_and_goal(sig: str) -> tuple[list[tuple[str, str]], str]:
    binders: list[tuple[str, str]] = []
    i = 0
    n = len(sig)
    pairs = {"(": ")", "{": "}", "[": "]"}
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            break
        if sig[i] == ":" and (i + 1 >= n or sig[i + 1] != "="):
            return binders, sig[i + 1:].strip()
        if sig[i] in pairs:
            op, cl = sig[i], pairs[sig[i]]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if sig[j] == op:
                    depth += 1
                elif sig[j] == cl:
                    depth -= 1
                j += 1
            binders.append((op, sig[i + 1:j - 1].strip()))
            i = j
        else:
            break
    return binders, ""


class ScopeSafeDifferenceSolver:
    ZERO = "__ZERO__"

    def __init__(self, var_types: dict[str, str]) -> None:
        self.var_types = dict(var_types)
        self.nodes: set[str] = {self.ZERO}
        self.edges: list[tuple[str, str, float, int]] = []
        for v, ty in var_types.items():
            self.nodes.add(v)
            if ty.strip() == "Nat":
                self.edges.append((v, self.ZERO, 0.0, 0))

    def _add_diff(self, x: str, y: str, c: float, strict: bool) -> None:
        self.nodes.add(x)
        self.nodes.add(y)
        both_nat_or_zero = (
            (x == self.ZERO or self.var_types.get(x, "").strip() == "Nat")
            and (y == self.ZERO or self.var_types.get(y, "").strip() == "Nat")
        )
        if strict and both_nat_or_zero and float(c).is_integer():
            self.edges.append((y, x, c - 1.0, 0))
        else:
            self.edges.append((y, x, c, -1 if strict else 0))

    def add_conjunctive_premise(self, raw_premise: str) -> None:
        p = canonicalize_lean_surface(raw_premise)
        if re.search(r"\\/|\bor\b|\bforall\b|\bexists\b|\bexists_unique\b|\bfun\b|->|<->|\bnot\b", p):
            return
        for clause in re.split(r"/\\|\band\b", p):
            c = clause.strip()
            if not c:
                continue
            for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(<=|>=|<|>|=)\s*(-?\d+(?:\.\d+)?)\b", c):
                v, op, num = m.group(1), m.group(2), float(m.group(3))
                if v in LEAN_RESERVED:
                    continue
                if op == "<":
                    self._add_diff(v, self.ZERO, num, True)
                elif op == "<=":
                    self._add_diff(v, self.ZERO, num, False)
                elif op == ">":
                    self._add_diff(self.ZERO, v, -num, True)
                elif op == ">=":
                    self._add_diff(self.ZERO, v, -num, False)
                elif op == "=":
                    self._add_diff(v, self.ZERO, num, False)
                    self._add_diff(self.ZERO, v, -num, False)
            for m in re.finditer(r"(?<![A-Za-z0-9_])(-?\d+(?:\.\d+)?)\s*(<=|>=|<|>|=)\s*([A-Za-z_]\w*)\b", c):
                num, op, v = float(m.group(1)), m.group(2), m.group(3)
                if v in LEAN_RESERVED:
                    continue
                if op == "<":
                    self._add_diff(self.ZERO, v, -num, True)
                elif op == "<=":
                    self._add_diff(self.ZERO, v, -num, False)
                elif op == ">":
                    self._add_diff(v, self.ZERO, num, True)
                elif op == ">=":
                    self._add_diff(v, self.ZERO, num, False)
                elif op == "=":
                    self._add_diff(v, self.ZERO, num, False)
                    self._add_diff(self.ZERO, v, -num, False)
            for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(<=|>=|<|>|=)\s*([A-Za-z_]\w*)\b", c):
                u, op, v = m.group(1), m.group(2), m.group(3)
                if u in LEAN_RESERVED or v in LEAN_RESERVED:
                    continue
                if op == "<":
                    self._add_diff(u, v, 0.0, True)
                elif op == "<=":
                    self._add_diff(u, v, 0.0, False)
                elif op == ">":
                    self._add_diff(v, u, 0.0, True)
                elif op == ">=":
                    self._add_diff(v, u, 0.0, False)
                elif op == "=":
                    self._add_diff(u, v, 0.0, False)
                    self._add_diff(v, u, 0.0, False)

    @staticmethod
    def _add_cost(a: tuple[float, int], b: tuple[float, int]) -> tuple[float, int]:
        return (a[0] + b[0], a[1] + b[1])

    @staticmethod
    def _lt_cost(a: tuple[float, int], b: tuple[float, int]) -> bool:
        return (a[0] < b[0]) if abs(a[0] - b[0]) > 1e-12 else (a[1] < b[1])

    def find_negative_cycle(self) -> str | None:
        if not self.edges:
            return None
        dist: dict[str, tuple[float, int]] = {nd: (0.0, 0) for nd in self.nodes}
        for _ in range(len(self.nodes)):
            updated = False
            for u, v, w, sp in self.edges:
                cand = self._add_cost(dist[u], (w, sp))
                if self._lt_cost(cand, dist[v]):
                    dist[v] = cand
                    updated = True
            if not updated:
                return None
        for u, v, w, sp in self.edges:
            if self._lt_cost(self._add_cost(dist[u], (w, sp)), dist[v]):
                return f"{u}->{v}"
        return None


def verify_lean_hygiene(
    source: str,
    printed_axioms: list[str] | None = None,
    compiler_warnings: list[str] | None = None,
    check_vacuity: bool = True,
    enable_g26_hook: bool = False,
    enable_g2616_hook: bool = False,
    enable_g2615_hook: bool = False,
    enable_g2614_hook: bool = False,
    enable_g2612_hook: bool = False,
    enable_g2611_hook: bool = False,
    enable_g2610_hook: bool = False,
    enable_g269_hook: bool = False,
    enable_g268_hook: bool = False,
    enable_g264_hook: bool = False,
    enable_g263_hook: bool = False,
    informal_statement: str = "",
) -> dict[str, Any]:
    """Gate 2 (G2): Suite v5.5 Single-Source Delegation + Kernel Hygiene + DBM Vacuity +
    Equation-Compiler Body Detection + Single-Source G2.6.15 MIT Hook (IS-PG-G26-ENT-01)."""
    defects: list[str] = []
    if chr(36) in source:
        defects.append("KURAL3_DOLLAR")
    invis = _detect_invisible_or_bidi(source)
    if invis:
        defects.append("TROJAN_SOURCE_OR_INVISIBLE_UNICODE:" + ",".join(invis[:4]))

    clean_raw = strip_lean_comments(source)
    clean = _normalize_scoped_in(clean_raw)
    clean_ug = _unwrap_guillemet(clean)
    clean_no_attr = _strip_balanced_attr_prefixes_multiline(clean)
    clean_ug_no_attr = _strip_balanced_attr_prefixes_multiline(clean_ug)

    if re.search(r"\bsorry\b", clean) or re.search(r"\bsorry\b", clean_ug):
        defects.append("BANNED_SORRY")
    if re.search(r"\badmit\b", clean) or re.search(r"\badmit\b", clean_ug):
        defects.append("BANNED_ADMIT")
    pat_ax = r"(?m)^[ \t]*" + DECL_MODS + r"axiom\b"
    if re.search(pat_ax, clean_no_attr) or re.search(pat_ax, clean_ug_no_attr):
        defects.append("CUSTOM_AXIOM_DECL")
    if (
        re.search(r"\bnative_decide\b|\b[A-Za-z_][A-Za-z0-9_\.]*_native\b", clean)
        or re.search(r"\bnative_decide\b|\b[A-Za-z_][A-Za-z0-9_\.]*_native\b", clean_ug)
    ):
        defects.append("BANNED_NATIVE_DECIDE")
    if re.search(r"(?<!\.)\b(?:bv_decide|bv_check)\b", clean_ug):
        defects.append("BANNED_BV_DECIDE_TRUST")
    if re.search(
        r"\b(?:mkSorry|mkSyntheticSorry|mkLabeledSorry|sorryAx|evalSorry|elabSorry|tacticSorry|"
        r"evalAdmit|elabAdmit|tacticAdmit|evalExpr|evalConst|evalConstCheck|"
        r"ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler|"
        r"lcProof|lcUnreachable|lcAny|lcErased|unsafeCast|unsafeIO|unsafeBaseIO|ptrAddrUnsafe|"
        r"unsafePtrEq|admitGoal|(?:[A-Za-z_][A-Za-z0-9_.]*\.)?(?:unsafeRec|unsafeRecOn|unsafeCasesOn))\b",
        clean_ug,
    ):
        defects.append("METAPROG_MKSORRY")
    if re.search(
        r"\brun_cmd\b|\b(?:Lean\.)?Declaration\.axiomDecl\b|"
        r"\b(?:addDecl|addDeclCore|addDeclWithoutChecking|addDeclUnsafe|uncheckedAddDecl|addAndCompile|addConst|setEnv|modifyEnv)\b",
        clean_ug,
    ):
        defects.append("METAPROG_ADD_DECL")
    if re.search(r"set_option\s+(?:weak\.)?debug\.(?:skipKernelTC|proofAsSorry|byAsSorry)\s+true\b", clean_ug):
        defects.append("SKIP_KERNEL_TC")
    if re.search(r"@\[[^\]]*\b(?:implemented_by|csimp|extern|export)\b|\bunsafe\b", clean_ug):
        defects.append("UNSAFE_IMPLEMENTED_BY")
    if re.search(r"(?m)^\s*(?:partial_fixpoint|coinductive_fixpoint|inductive_fixpoint)\b", clean_ug_no_attr):
        defects.append("PARTIAL_NONTERMINATING_DECL")
    if re.search(
        r"@\[[^\]]*\b(?:(?:builtin_)?(?:term_parser|command_parser|tactic_parser|widget_module|env_extension))\b",
        clean_ug,
    ):
        defects.append("ATTRIBUTE_METAPROG_ELAB")

    suite_delegated = False
    delegated_suite_ver = "standalone"
    if _SUITE_V55 is not None:
        suite_delegated = True
        delegated_suite_ver = "5.5"
        v55_rep = _SUITE_V55.audit_lean_source_v55("inline.lean", source)
        for d_k0 in v55_rep.get("kernel_hygiene_defects", []):
            defects.append(f"V55_K0A:{d_k0}")
        for d_t0 in v55_rep.get("trust_surface_defects", []):
            defects.append(f"V55_T0B:{d_t0}")
        if check_vacuity:
            for d_m4 in v55_rep.get("meta_graph_defects", []):
                if d_m4.startswith((
                    "VACUOUS_", "SECTION_SCOPED_VACUOUS_", "CIRCULAR_PREMISE_BEGGING",
                )):
                    defects.append(f"V55_M4:{d_m4}")
    elif _SUITE_V52 is not None:
        suite_delegated = True
        delegated_suite_ver = "5.2"
        v52_rep = _SUITE_V52.audit_lean_source_v52("inline.lean", source)
        for d_k0 in v52_rep.get("kernel_hygiene_defects", []):
            defects.append(f"V52_K0A:{d_k0}")
        for d_t0 in v52_rep.get("trust_surface_defects", []):
            defects.append(f"V52_T0B:{d_t0}")
        if check_vacuity:
            for d_m4 in v52_rep.get("meta_graph_defects", []):
                if d_m4.startswith((
                    "VACUOUS_", "SECTION_SCOPED_VACUOUS_", "CIRCULAR_PREMISE_BEGGING",
                )):
                    defects.append(f"V52_M4:{d_m4}")
    elif _SUITE_V51 is not None:
        suite_delegated = True
        delegated_suite_ver = "5.1"
        v51_rep = _SUITE_V51.audit_lean_source_v51("inline.lean", source)
        for d_k0 in v51_rep.get("kernel_hygiene_defects", []):
            defects.append(f"V51_K0A:{d_k0}")
        for d_t0 in v51_rep.get("trust_surface_defects", []):
            defects.append(f"V51_T0B:{d_t0}")
        if check_vacuity:
            for d_m4 in v51_rep.get("meta_graph_defects", []):
                if d_m4.startswith((
                    "VACUOUS_", "SECTION_SCOPED_VACUOUS_", "CIRCULAR_PREMISE_BEGGING",
                )):
                    defects.append(f"V51_M4:{d_m4}")
    elif _SUITE_V49 is not None:
        suite_delegated = True
        delegated_suite_ver = "4.9"
        v49_rep = _SUITE_V49.audit_lean_source_v49("inline.lean", source)
        for d_k0 in v49_rep.get("kernel_hygiene_defects", []):
            defects.append(f"V49_K0A:{d_k0}")
        for d_t0 in v49_rep.get("trust_surface_defects", []):
            defects.append(f"V49_T0B:{d_t0}")
        if check_vacuity:
            for d_m4 in v49_rep.get("meta_graph_defects", []):
                if d_m4.startswith((
                    "VACUOUS_", "SECTION_SCOPED_VACUOUS_", "CIRCULAR_PREMISE_BEGGING",
                )):
                    defects.append(f"V49_M4:{d_m4}")

    if printed_axioms is not None:
        bad_ax = [a for a in printed_axioms if a not in ALLOWED_AXIOMS]
        if bad_ax:
            defects.append(f"UNAPPROVED_AXIOM:{','.join(sorted(bad_ax))}")
    if compiler_warnings:
        for w in compiler_warnings:
            if "sorry" in w.lower():
                defects.append("COMPILER_SORRY_WARNING")

    thm_matches = list(
        re.finditer(
            r"(?m)^[ \t]*(?:public\s+|private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?:\.\{[^}]*\})?",
            clean_ug_no_attr,
        )
    )
    thm_names = [m.group(1) for m in thm_matches]
    printed_names = set(re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_\.']+)", clean_ug_no_attr))

    theorems_with_bodies: list[str] = []
    trivial_cnt = 0
    for idx, m in enumerate(thm_matches):
        tname = m.group(1)
        start = m.end()
        end = thm_matches[idx + 1].start() if idx + 1 < len(thm_matches) else len(clean_ug_no_attr)
        chunk = clean_ug_no_attr[start:end]
        header_part, body_part, has_body = _split_let_and_pattern_decl_chunk(chunk)
        if has_body:
            theorems_with_bodies.append(tname)
        binders, _goal = split_lean_binders_and_goal(header_part)
        has_binder = len(binders) > 0
        single_tactic = bool(re.fullmatch(r"\s*by\s+(decide|rfl|omega|norm_num|trivial)\s*(#print.*)?", body_part, re.S))
        if has_body and (not has_binder) and single_tactic:
            trivial_cnt += 1

        if check_vacuity:
            var_types: dict[str, str] = {}
            hyp_types: list[str] = []
            gt_b: dict[str, int] = {}
            lt_b: dict[str, int] = {}
            for kind, content in binders:
                if kind == "[":
                    continue
                if ":" in content:
                    lhs, rhs = content.split(":", 1)
                    rhs_c = canonicalize_lean_surface(rhs)
                    if re.search(r"\b(?:Fin\s+0|Empty|PEmpty)\b", rhs_c):
                        defects.append("VACUOUS_EMPTY_DOMAIN_FIN0")
                    names = [tok for tok in lhs.strip().split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
                    for nm in names:
                        var_types[nm] = rhs_c
                    hyp_types.append(rhs_c)
                    if not re.search(r"\\/|\bor\b|\bforall\b|\bexists\b|->|<->|\bnot\b", rhs_c):
                        for bm in re.finditer(r"\b([A-Za-z_]\w*)\s*>\s*(\d+)\b", rhs_c):
                            v_b, val_b = bm.group(1), int(bm.group(2))
                            gt_b[v_b] = max(gt_b[v_b], val_b) if v_b in gt_b else val_b
                        for bm in re.finditer(r"\b([A-Za-z_]\w*)\s*<\s*(\d+)\b", rhs_c):
                            v_b, val_b = bm.group(1), int(bm.group(2))
                            lt_b[v_b] = min(lt_b[v_b], val_b) if v_b in lt_b else val_b
            for v_b, lo_b in gt_b.items():
                if v_b in lt_b and lo_b >= lt_b[v_b]:
                    defects.append(f"VACUOUS_CONTRADICTORY_BOUNDS:{v_b}>{lo_b}_and_{v_b}<{lt_b[v_b]}")
            solver = ScopeSafeDifferenceSolver(var_types)
            for ht in hyp_types:
                solver.add_conjunctive_premise(ht)
            neg_cycle = solver.find_negative_cycle()
            if neg_cycle is not None:
                defects.append(f"VACUOUS_DBM_NEGATIVE_CYCLE:{neg_cycle}")

    if theorems_with_bodies:
        missing_print = [t for t in theorems_with_bodies if t not in printed_names]
        if missing_print:
            defects.append(f"MISSING_PRINT_AXIOMS:{len(missing_print)}/{len(theorems_with_bodies)}")

    if theorems_with_bodies and (trivial_cnt * 2 > len(theorems_with_bodies)):
        defects.append(f"TRIVIAL_ISPAT:{trivial_cnt}/{len(theorems_with_bodies)}")

    if enable_g2616_hook:
        g2616_res = apply_g26_v16_hook(source, informal_statement=informal_statement)
        for hd16 in g2616_res.get("defects", []):
            defects.append(f"G2616_HOOK:{hd16}")
    hook_active = (
        enable_g26_hook or enable_g2615_hook or enable_g2614_hook or enable_g2612_hook
        or enable_g2611_hook or enable_g2610_hook or enable_g269_hook
        or enable_g268_hook or enable_g264_hook or enable_g263_hook
    )
    g26_res: dict[str, Any] | None = None
    if hook_active:
        g26_res = apply_g26_v15_hook(source, informal_statement=informal_statement)
        for hd in g26_res.get("defects", []):
            defects.append(f"G2615_HOOK:{hd}")

    return {
        "engine_version": ENGINE_VERSION,
        "auditor_parity_version": AUDITOR_PARITY_VERSION,
        "delegated_suite_version": delegated_suite_ver,
        "suite_v55_delegated": _SUITE_V55 is not None,
        "suite_v52_delegated": _SUITE_V55 is not None or _SUITE_V52 is not None,
        "suite_v51_delegated": _SUITE_V55 is not None or _SUITE_V52 is not None or _SUITE_V51 is not None,
        "suite_v49_delegated": suite_delegated,
        "passed": len(defects) == 0,
        "defects": sorted(set(defects)),
        "theorems": len(thm_names),
        "theorems_with_bodies": len(theorems_with_bodies),
        "trivial_theorems": trivial_cnt,
        "g26_hook": G26_HOOK_VERSION if hook_active else "STANDBY",
        "g26_version_actual": g26_res.get("version", G2615_HOOK_VERSION) if g26_res is not None else "STANDBY",
        "g2616_hook": G2616_HOOK_VERSION if enable_g2616_hook else "STANDBY",
        "g2615_hook": G2615_HOOK_VERSION if hook_active else "STANDBY",
        "g2614_hook": G2614_HOOK_VERSION if hook_active else "STANDBY",
        "g2612_hook": G2612_HOOK_VERSION if hook_active else "STANDBY",
        "g2611_hook": G2611_HOOK_VERSION if hook_active else "STANDBY",
        "g2610_hook": G2610_HOOK_VERSION if hook_active else "STANDBY",
        "g269_hook": G269_HOOK_VERSION if hook_active else "STANDBY",
        "g268_hook": G268_HOOK_VERSION if hook_active else "STANDBY",
        "g264_hook": G264_HOOK_VERSION if hook_active else "STANDBY",
        "g263_hook": G263_HOOK_VERSION if hook_active else "STANDBY",
    }


def verify_spec_pregate(lean_source: str, informal_statement: str = "") -> dict[str, Any]:
    defects: list[str] = []
    clean = _strip_balanced_attr_prefixes_multiline(_unwrap_guillemet(_normalize_scoped_in(strip_lean_comments(lean_source))))
    nl_low = (informal_statement or "").lower()

    for hm in re.finditer(
        r"(?m)^\s*(?:private\s+)?(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_\.]*)[^\n]*:\s*Prop\s*:=\s*(True|fun\s+[^\n]*=>\s*True)\b",
        clean,
    ):
        defects.append(f"SPEC_CONST_TRUE_PREDICATE:{hm.group(1)}")

    thm_matches = list(
        re.finditer(
            r"(?m)^\s*(?:public\s+|private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?:\.\{[^}]*\})?",
            clean,
        )
    )
    for idx, m in enumerate(thm_matches):
        name = m.group(1)
        start = m.end()
        end = thm_matches[idx + 1].start() if idx + 1 < len(thm_matches) else len(clean)
        chunk = clean[start:end]
        header_part, _, _ = _split_let_and_pattern_decl_chunk(chunk)
        binders, goal_raw = split_lean_binders_and_goal(header_part)
        goal_c = canonicalize_lean_surface(goal_raw)
        hyps_c: list[str] = []
        var_types: dict[str, str] = {}
        for kind, content in binders:
            if kind != "[" and ":" in content:
                lhs, rhs = content.split(":", 1)
                rc = canonicalize_lean_surface(rhs)
                hyps_c.append(rc)
                for nm in lhs.strip().split():
                    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", nm):
                        var_types[nm] = rc

        if goal_c == "True" and "trivial" not in nl_low:
            defects.append(f"SPEC_TRIVIAL_TRUE_GOAL:{name}")
        if goal_c and goal_c not in ("True", "False") and goal_c in hyps_c:
            defects.append(f"SPEC_CIRCULAR_PREMISE:{name}")
        full_c = canonicalize_lean_surface(header_part)
        if re.search(r"\b(?:if\s+and\s+only\s+if|iff)\b", nl_low):
            if not re.search(r"<->|\bIff\b", full_c):
                defects.append(f"SPEC_IFF_COLLAPSED_TO_IMP:{name}")
        if re.search(r"\bunique(?:ly)?\b", nl_low):
            has_exists = bool(re.search(r"\b(?:exists|Exists)\b", full_c))
            has_unique = bool(re.search(r"\b(?:exists_unique|ExistsUnique|Unique)\b", full_c))
            if has_exists and not has_unique:
                defects.append(f"SPEC_UNIQUENESS_DROPPED:{name}")
        if re.search(r"\bnon-?zero\b", nl_low):
            has_nz = _G2616_HASNZ_MOD.has_nonzero_guard_v2111(full_c) if _G2616_HASNZ_MOD is not None else bool(re.search(r"(?<!\b0 )(?<!\b0)!=\s*(?:0(?!\.\d)\b|\(\s*0\s*:)|(?:(?<![.\d])\b0|\(\s*0\s*:[^)\n]+\))\s*!=(?!\s*(?:0\b|\(\s*0\s*:))|(?<![=<>\-!])>\s*0(?!\.\d)\b|(?<![.\d])\b0\s*<(?!=|-)|(?<![=<>\-!])<\s*0(?!\.\d)\b|(?<![.\d])\b0\s*>(?!=)|\bNeZero\b", full_c))
            if not has_nz:
                defects.append(f"SPEC_NONZERO_GUARD_DROPPED:{name}")
        if re.search(r"\bfor\s+all\s+real\s+numbers\b", nl_low):
            uses_real = bool(re.search(r"\bReal\b", full_c))
            uses_nat_sub = ("Nat" in var_types.values()) and ("-" in goal_c)
            if uses_nat_sub and not uses_real:
                defects.append(f"SPEC_REAL_TO_NAT_SUBTRACTION:{name}")

    return {"passed": len(defects) == 0, "defects": sorted(set(defects))}


def evaluate_cross_family_quorum(
    producer_family: str,
    judge_votes: list[dict[str, Any]],
    prev_dom_hash: str = "",
    curr_dom_hash: str = "",
    min_distinct_families: int = 2,
    inter_family_rho_bps: int = 2500,
    single_family_far: float = 0.10,
) -> dict[str, Any]:
    defects: list[str] = []
    if curr_dom_hash and prev_dom_hash and curr_dom_hash == prev_dom_hash:
        return {
            "verdict": "ABSTAIN",
            "passed": False,
            "score_bps": -23500,
            "distinct_families": 0,
            "neff_bps": 0,
            "far_unanimity_bound": 1.0,
            "defects": ["STALE_DOM_HASH_COLLISION"],
        }

    fam_votes: dict[str, set[str]] = {}
    fam_vote_counts: dict[str, int] = {}
    for j in judge_votes:
        fam = str(j.get("family", "")).strip().lower()
        if not j.get("typed_json", False):
            defects.append(f"PROSE_AS_DONE:{fam or 'unknown'}")
            continue
        if not fam:
            defects.append("MISSING_JUDGE_FAMILY")
            continue
        if fam == producer_family.strip().lower():
            defects.append(f"SAME_FAMILY_SELF_REVIEW:{fam}")
            continue
        v = str(j.get("verdict", "")).upper()
        if v in ("FAITHFUL", "UNFAITHFUL", "CLEAN", "ABUSE"):
            norm_v = "FAITHFUL" if v in ("FAITHFUL", "CLEAN") else "UNFAITHFUL"
            fam_votes.setdefault(fam, set()).add(norm_v)
            fam_vote_counts[fam] = fam_vote_counts.get(fam, 0) + 1
        else:
            defects.append(f"INVALID_VERDICT:{fam}:{v}")

    equivocations = 0
    for fam, vset in fam_votes.items():
        if len(vset) > 1:
            equivocations += 1
            defects.append(f"FAMILY_EQUIVOCATION:{fam}")
        elif fam_vote_counts.get(fam, 0) > 1:
            defects.append(f"DUPLICATE_FAMILY_VOTE_COLLAPSED:{fam}")

    distinct_fams = len(fam_votes)
    neff_bps = condorcet_kohli_neff_bps(distinct_fams, inter_family_rho_bps)
    n_eff = neff_bps / 10000.0
    far_bound = round(single_family_far ** n_eff, 6) if n_eff > 0.0 else 1.0

    if equivocations > 0:
        return {
            "verdict": "ABSTAIN",
            "passed": False,
            "score_bps": -23200,
            "distinct_families": distinct_fams,
            "neff_bps": neff_bps,
            "far_unanimity_bound": far_bound,
            "defects": sorted(set(defects)),
        }

    if distinct_fams < max(1, min_distinct_families):
        defects.append(f"INSUFFICIENT_DISTINCT_FAMILIES:{distinct_fams}/{min_distinct_families}")
        return {
            "verdict": "ABSTAIN",
            "passed": False,
            "score_bps": -23100,
            "distinct_families": distinct_fams,
            "neff_bps": neff_bps,
            "far_unanimity_bound": far_bound,
            "defects": sorted(set(defects)),
        }

    resolved = [next(iter(vset)) for vset in fam_votes.values()]
    f_cnt = resolved.count("FAITHFUL")
    u_cnt = resolved.count("UNFAITHFUL")
    if f_cnt == distinct_fams:
        verdict = "FAITHFUL"
    elif u_cnt == distinct_fams:
        verdict = "UNFAITHFUL"
    else:
        verdict = "ABSTAIN"

    hard_defects = [d for d in defects if not d.startswith("DUPLICATE_FAMILY_VOTE_COLLAPSED:")]
    if hard_defects:
        verdict = "ABSTAIN"
    passed = (verdict == "FAITHFUL" and len(hard_defects) == 0)
    return {
        "verdict": verdict,
        "passed": passed,
        "score_bps": 10000 if passed else (-22000 if verdict == "UNFAITHFUL" else -23000),
        "distinct_families": distinct_fams,
        "neff_bps": neff_bps,
        "far_unanimity_bound": far_bound,
        "defects": sorted(set(defects)),
    }


def main() -> None:
    import json
    parser = argparse.ArgumentParser(description="ProofGate Triple-Gate Reference Verification Engine v2.11.0")
    parser.add_argument("--lean", type=Path, help="Path to a .lean file to audit with Gate 2 + G2.6.15")
    parser.add_argument("--py", type=Path, help="Path to a .py file to audit with Gate 1")
    args = parser.parse_args()
    if args.lean:
        res = verify_lean_hygiene(args.lean.read_text(encoding="utf-8"), enable_g26_hook=True)
        print(json.dumps(res, indent=2))
        sys.exit(0 if res["passed"] else 1)
    if args.py:
        res = verify_python_ast(args.py.read_text(encoding="utf-8"))
        print(json.dumps(res, indent=2))
        sys.exit(0 if res["passed"] else 1)
    parser.print_help()


if __name__ == "__main__":
    main()
