#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate v12.1 SpacedInterp-BiDi / InChain-Forall-PatMatch / StrictOrder-NatLt0 / ZeroCtor-Inductive / AttrAxiom-SorryAx-SkipTC / FailClosed-Sealer Zero-Dunder Gate.

Closes 6 constructive counter-model defect classes proven on
tools/proofgate_v120_interpcomment_negbool_paramind_directive_gate.py:
1) V120-D1 (V347): Whitespace-tolerant interpolated-string prefix (`s! "..."`,
   `f! "..."`, `m! "..."`) in both outer and nested brace lexing plus Trojan
   Source Unicode BiDi override/isolate and lone UTF-16 surrogate guard.
2) V120-D2 (V348): Mid-line `in`-chained theorem scanner (`open Nat in theorem`),
   depth-aware `∀`/`forall` binder extraction into hypothesis atoms (instead of
   dropping quantified binders), and pattern-matching theorem header boundary
   (`\n  | ...` without `:=`) eliminating proof-body false positives.
3) V120-D3 (V349): Strict order irreflexivity (`n < n`, `n > n`), `Nat` negativity
   (`n < 0`, `0 > n` for Nat-typed binders), and cross-hypothesis order
   contradictions (`{a < b, b < a}`, `{a < b, b ≤ a}`, `{a < b, a = b}`).
4) V120-D4 (V350): Zero-constructor uninhabited inductive detector covering
   both 0-arity (`inductive MyVoid : Prop`) and indexed families
   (`inductive MyVoidNat : Nat → Prop`).
5) V120-D5 (V351): Expanded kernel/front-end escape scanner catching
   attribute-prefixed or `in`-chained `axiom`/`unsafe` (`@[simp] axiom`),
   `sorryAx`, unqualified `ofReduceBool`/`trustCompiler`, `set_option
   debug.skipKernelTC true`, and `@[csimp]`/`attribute [csimp]`.
6) V120-D6 (V352): Shared strict SemVer validator (`_validate_semver_v121`),
   pre-sign invariant validation in `build_canonical_kenv_v121_receipt`,
   symmetric `expected_lean_version` bounds/flags check in
   `verify_kenv_v121_receipt`, and exception-free fail-closed
   `audit_and_seal_lean_source_v121`.
7) Preserves CPython [-5..256] immortal-singleton IS_OP zero-dunder Pure-AST
   K3 step-4 supermodular gate (0-Import/0-Call/0-Attribute/0-Try/0-Loop/0-Match/
   0-JoinedStr/0-chr36).
KURAL-3 compliant: 0 chr(36).
"""
from __future__ import annotations

import ast
import hashlib
import hmac
import json
import math
import re
from typing import Any

EXPECTED_SCHEMA = "alplab.kernel_env_meta_whnf.v121"
EXPECTED_SCOPE = "KERNEL_LEVEL_AUDIT"
EXPECTED_PREFIX = "KENV_V121_JSON:"
HMAC_DOMAIN = "ALPLAB_KENV_V121_HMAC_V1"
MIN_LEAN_VERSION = (4, 35, 0)
MAX_SEMVER_LEN = 64
MAX_RECEIPT_LEN = 4096
MAX_JSON_DEPTH = 4
MAX_SEMVER_MAJOR = 99
MAX_SEMVER_MINOR = 999
MAX_SEMVER_PATCH = 999
MIN_HMAC_KEY_BYTES = 32
MIN_HMAC_KEY_UNIQUE_BYTES = 8
MAX_FORMAL_THEOREMS = 1_000_000

FIXED_WIDTH_BITS: dict[str, int] = {
    "UInt8": 8,
    "UInt16": 16,
    "UInt32": 32,
    "UInt64": 64,
    "USize": 64,
}

EXPECTED_RECEIPT_KEYS_V121: frozenset[str] = frozenset({
    "schema", "verification_scope", "lean_version", "formal_theorems",
    "trust_level", "warning_as_error", "preflight_findings_count",
    "sorry_ax_count", "duplicate_axiom_decls", "unexpected_axiom_decls",
    "malformed_axiom_decls", "diagnostic_taint_lines",
    "source_sha256", "axioms_sha256", "receipt_hmac_sha256",
})

_UID = r"[^\W\d][\w'!?\u2080-\u2089\u2070-\u2079\u2090-\u209c]*"
_BINDER_NAMES = rf"(?:{_UID}|_)(?:\s+(?:{_UID}|_))*"
_BOPEN = r"[(\{\[\u2983]"
_BCLOSE = r"[)\}\]\u2984]"
_HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z", re.ASCII)
_SEMVER_RE = re.compile(
    r"\A(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)"
    r"(?:-((?:0|[1-9][0-9]*|[0-9]*[A-Za-z-][0-9A-Za-z-]*)"
    r"(?:\.(?:0|[1-9][0-9]*|[0-9]*[A-Za-z-][0-9A-Za-z-]*))*))?"
    r"(?:\+([0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?\Z",
    re.ASCII,
)
_TROJAN_BIDI_SURR_RE = re.compile(
    r"[\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069\ud800-\udfff]"
)
_FORBIDDEN_CTRL_SURR_ZS_RE = re.compile(
    r"[\x00-\x1f\x7f-\x9f\u00a0\u00ad\u034f\u0600-\u0605\u061c\u070f\u115f\u1160\u1680\u17b4\u17b5\u180e"
    r"\u2000-\u200f\u2028-\u202f\u205f-\u2064\u2066-\u206f\u2800\u3000\u3164\ud800-\udfff"
    r"\ufe00-\ufe0f\ufeff\uffa0\ufff9-\ufffb"
    r"\U0001bca0-\U0001bca3\U0001d173-\U0001d17a\U000e0000-\U000e007f\U000e0100-\U000e01ef]"
)
_RESERVED_NAMES = frozenset({
    "theorem", "lemma", "def", "abbrev", "example", "inductive", "structure", "class",
    "True", "False", "Empty", "PEmpty", "Nat", "Int", "Bool", "List", "Option", "Sum",
    "Prod", "PProd", "Sigma", "PSigma", "ULift", "PLift", "Subtype", "Fin", "And", "Or",
    "Not", "Iff", "Eq", "Ne", "Exists", "Ordering", "Except", "BitVec", "UInt8", "UInt16",
    "UInt32", "UInt64", "USize", "Prop", "Type", "Sort", "Unit", "String", "Char", "where",
    "extends", "with", "by",
})

_TOP_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|inductive|structure|class|instance|axiom|opaque|"
    r"namespace|section|end|mutual|notation|macro|macro_rules|syntax|prefix|infix|infixl|"
    r"infixr|postfix|variable|include|omit|open|set_option|attribute|#print|#check)\b"
)
_THEOREM_DECL_RE = re.compile(
    r"(?m)(?:^|\bin\s+)\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|example)\b"
)
_IND_DECL_RE = re.compile(
    rf"^\s*(?:private\s+|protected\s+)?inductive\s+({_UID})\s*(.*?):\s*"
    r"((?:(?:Nat|Bool)\s*(?:\u2192|->)\s*)*)(?:Prop|Type(?:\s+\d+)?)\b([^\n]*)"
)
_TYPED_SIGNED_INT_RE = re.compile(
    r"\A\(\s*(-?\d+)\s*:\s*(Int|Nat|UInt8|UInt16|UInt32|UInt64|USize)\s*\)\Z"
)
_TYPED_BITVEC_RE = re.compile(
    r"\A\(\s*(-?\d+)\s*:\s*BitVec\s+(\d+)\s*\)\Z"
)
_BITVEC_LIT_RE = re.compile(
    r"\A(?:\(\s*)?(\d+)#(\d+)(?:\s*:\s*BitVec\s+\d+)?(?:\s*\))?\Z"
)
_SIGNED_INT_RE = re.compile(r"\A(-?\d+)\Z")
_STR_TAG_RE = re.compile(r"\A__PG_STR_([0-9a-f]{16})__\Z")
_CHR_TAG_RE = re.compile(r"\A__PG_CHR_(\d+)__\Z")
_QUAD_SQ_RE = re.compile(
    rf"\A(?:({_UID})\s*\*\s*\1\s*=\s*(\d+)|(\d+)\s*=\s*({_UID})\s*\*\s*\4|"
    rf"({_UID})\s*\^\s*2\s*=\s*(\d+)|(\d+)\s*=\s*({_UID})\s*\^\s*2)\Z"
)
_POW_ZERO_RE = re.compile(
    rf"\A(?:([1-9]\d*)\s*\^\s*{_UID}\s*=\s*0|0\s*=\s*([1-9]\d*)\s*\^\s*{_UID})\Z"
)
_BEQ_GROUND_RE = re.compile(
    r"\A\(\s*(-?\d+|true|false)\s*==\s*(-?\d+|true|false)\s*\)\s*=\s*(true|false)\Z"
)
_BOOL_BINOP_RE = re.compile(
    r"\A\(\s*(true|false)\s*(&&|\|\|)\s*(true|false)\s*\)\s*=\s*(true|false)\Z"
)
_PROD_TUPLE_EQ_RE = re.compile(
    r"\A\(\s*(-?\d+|true|false)\s*,\s*(-?\d+|true|false)\s*\)\s*=\s*"
    r"\(\s*(-?\d+|true|false)\s*,\s*(-?\d+|true|false)\s*\)\Z"
)
_FIN_VAL_EQ_RE = re.compile(
    rf"\A(?:({_UID})\.(?:val|1)\s*=\s*(\d+)|(\d+)\s*=\s*({_UID})\.(?:val|1))\Z"
)
_FIN_VAL_GE_RE = re.compile(
    rf"\A(?:({_UID})\.(?:val|1)\s*(>=|\u2265|>)\s*(\d+)|(\d+)\s*(<=|\u2264|<)\s*({_UID})\.(?:val|1))\Z"
)
_LET_BIND_SEMI_OR_NL_RE = re.compile(
    rf"\Alet\s+({_UID})(?:\s*:\s*[^:=\n;]+)?\s*:=\s*([^;\n]+)(?:;|\n)\s*(.+)\Z",
    re.DOTALL,
)
_EXISTS_PREFIX_RE = re.compile(r"\A(?:\u2203|\bExists\b|\bexists\b)\s+[^,]+,\s*(.+)\Z", re.DOTALL)

_ESCAPE_ATTR_RE = re.compile(
    r"(?:@|\battribute\s+)\[[^\]]*\b(?:implemented_by|extern|csimp)\b[^\]]*\]"
)
_UNSAFE_OPTION_RE = re.compile(
    r"\bset_option\s+(?:warningAsError\s+false|debug\.skipKernelTC\s+true)\b"
)
_UNSOUND_PRIM_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|(?:Lean\.)?ofReduceBool|(?:Lean\.)?trustCompiler)\b"
)
_AXIOM_OR_UNSAFE_DECL_RE = re.compile(
    r"(?:^|[;\n]|\bin\s+)\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:axiom|unsafe)\b"
)


def _build_zerodunder_gate_v121():
    t_lit = ", ".join(str(i) for i in range(101))
    ood_vals = list(range(-5, 0)) + list(range(101, 257))
    ood_lit = ", ".join(str(i) for i in ood_vals)
    n_ood = len(ood_vals)

    ood_all_u1 = " or ".join(f"u1 is ood[{i}]" for i in range(n_ood))
    ood_all_u2 = " or ".join(f"u2 is ood[{i}]" for i in range(n_ood))
    ood_all_u3 = " or ".join(f"u3 is ood[{i}]" for i in range(n_ood))

    ood_p = " or ".join(
        [f"policy_ok is t[{k}]" for k in range(2, 101)]
        + [f"policy_ok is ood[{i}]" for i in range(n_ood)]
    )
    ood_o = " or ".join(
        [f"ood_ok is t[{k}]" for k in range(2, 101)]
        + [f"ood_ok is ood[{i}]" for i in range(n_ood)]
    )

    def _chain(var: str, dst: str, ood_cond: str) -> str:
        lines = [f"    {'if' if k == 0 else 'elif'} {var} is t[{k}]: {dst} = {k}" for k in range(101)]
        lines.append(f"    elif {ood_cond}: return -29000")
        lines.append("    else: return -30000")
        return "\n".join(lines)

    src = (
        "def proofgate_v121_zerodunder_k3s4_gate_bps(policy_ok: int, ood_ok: int, u1: int, u2: int, u3: int) -> int:\n"
        f"    t = ({t_lit})\n"
        f"    ood = ({ood_lit})\n"
        "    if policy_ok is t[0]: p = 0\n"
        "    elif policy_ok is t[1]: p = 1\n"
        f"    elif {ood_p}: return -29000\n"
        "    else: return -30000\n"
        "    if ood_ok is t[0]: o = 0\n"
        "    elif ood_ok is t[1]: o = 1\n"
        f"    elif {ood_o}: return -29000\n"
        "    else: return -30000\n"
        + _chain("u1", "v1", ood_all_u1) + "\n"
        + _chain("u2", "v2", ood_all_u2) + "\n"
        + _chain("u3", "v3", ood_all_u3) + "\n"
        "    if o == 0: return -29000\n"
        "    if p == 0: return -26000\n"
        "    q1 = v1 // 4\n"
        "    q2 = v2 // 4\n"
        "    q3 = v3 // 4\n"
        "    return 4200 + 11 * v1 + 11 * v2 + 10 * v3 + q1 * q2 + q1 * q3 + q2 * q3\n"
    )
    ns: dict[str, Any] = {}
    exec(src, ns)
    return ns["proofgate_v121_zerodunder_k3s4_gate_bps"], src


proofgate_v121_zerodunder_k3s4_gate_bps, _GATE_V121_SRC = _build_zerodunder_gate_v121()


def _match_interp_prefix_v121(src: str, pos: int) -> int | None:
    """V347: Match `s!`, `f!`, `m!` followed by optional whitespace and `"`, returning quote pos."""
    n = len(src)
    if pos + 2 >= n:
        return None
    if src[pos] not in ("s", "f", "m") or src[pos + 1] != "!":
        return None
    if pos > 0 and (src[pos - 1].isalnum() or src[pos - 1] == "_"):
        return None
    j = pos + 2
    while j < n and src[j] in " \t\r\n":
        j += 1
    if j < n and src[j] == '"':
        return j
    return None


def _match_char_literal_len_v121(src: str, pos: int) -> tuple[int, int] | None:
    n = len(src)
    if pos >= n or src[pos] != "'":
        return None
    if pos > 0 and (src[pos - 1].isalnum() or src[pos - 1] in "_'"):
        return None
    if pos + 2 < n and src[pos + 1] != "\\" and src[pos + 1] != "'" and src[pos + 2] == "'":
        return (3, ord(src[pos + 1]))
    if pos + 3 < n and src[pos + 1] == "\\" and src[pos + 3] == "'":
        esc_map = {"n": 10, "r": 13, "t": 9, "\\": 92, "'": 39, '"': 34, "0": 0}
        return (4, esc_map.get(src[pos + 2], ord(src[pos + 2])))
    if pos + 5 < n and src[pos + 1] == "\\" and src[pos + 2] == "x" and src[pos + 5] == "'":
        hx = src[pos + 3 : pos + 5]
        if all(c in "0123456789abcdefABCDEF" for c in hx):
            return (6, int(hx, 16))
    if pos + 7 < n and src[pos + 1] == "\\" and src[pos + 2] == "u" and src[pos + 7] == "'":
        hx = src[pos + 3 : pos + 7]
        if all(c in "0123456789abcdefABCDEF" for c in hx):
            return (8, int(hx, 16))
    return None


def _tag_str_literal_v121(raw_content: str) -> str:
    digest = hashlib.sha256(raw_content.encode("utf-8", errors="surrogatepass")).hexdigest()[:16]
    return f"__PG_STR_{digest}__"


def _scan_raw_str_v121(src: str, pos: int) -> tuple[int, str] | None:
    n = len(src)
    if pos >= n or src[pos] != "r":
        return None
    if pos > 0 and (src[pos - 1].isalnum() or src[pos - 1] == "_"):
        return None
    if pos + 1 >= n or src[pos + 1] != "#":
        return None
    j = pos + 1
    while j < n and src[j] == "#":
        j += 1
    hashes = j - (pos + 1)
    if j >= n or src[j] != '"':
        return None
    close_seq = '"' + ("#" * hashes)
    end_pos = src.find(close_seq, j + 1)
    if end_pos == -1:
        return (n, src[j + 1 :])
    return (end_pos + len(close_seq), src[j + 1 : end_pos])


def _strip_comments_and_redact_lits_v121(src: str) -> str:
    """Lean 4 comment stripper & literal redactor with whitespace-tolerant interp strings (V347)."""
    out: list[str] = []
    n = len(src)
    i = 0

    def _scan_block_comment(pos: int) -> int:
        bdepth = 1
        pos += 2
        while pos < n and bdepth > 0:
            c0 = src[pos]
            c1 = src[pos + 1] if pos + 1 < n else ""
            if c0 == "/" and c1 == "-":
                bdepth += 1
                pos += 2
            elif c0 == "-" and c1 == "/":
                bdepth -= 1
                pos += 2
            else:
                pos += 1
        return pos

    def _scan_interp_str(quote_pos: int) -> int:
        pos = quote_pos + 1
        while pos < n:
            c = src[pos]
            if c == "\\" and pos + 1 < n:
                pos += 2
                continue
            if c == "{":
                bdepth = 1
                pos += 1
                while pos < n and bdepth > 0:
                    ic = src[pos]
                    inxt = src[pos + 1] if pos + 1 < n else ""
                    if ic == "/" and inxt == "-":
                        pos = _scan_block_comment(pos)
                        continue
                    if ic == "-" and inxt == "-":
                        pos += 2
                        while pos < n and src[pos] != "\n":
                            pos += 1
                        continue
                    if ic == "\u00ab":
                        eg = src.find("\u00bb", pos + 1)
                        pos = n if eg == -1 else eg + 1
                        continue
                    rs = _scan_raw_str_v121(src, pos)
                    if rs is not None:
                        pos = rs[0]
                        continue
                    cl = _match_char_literal_len_v121(src, pos)
                    if cl is not None:
                        pos += cl[0]
                        continue
                    qpos = _match_interp_prefix_v121(src, pos)
                    if qpos is not None:
                        pos = _scan_interp_str(qpos)
                        continue
                    if ic == '"':
                        pos += 1
                        while pos < n:
                            sc = src[pos]
                            if sc == "\\" and pos + 1 < n:
                                pos += 2
                                continue
                            pos += 1
                            if sc == '"':
                                break
                        continue
                    if ic == "{":
                        bdepth += 1
                    elif ic == "}":
                        bdepth -= 1
                    pos += 1
                continue
            pos += 1
            if c == '"':
                break
        return pos

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if ch == "\u00ab":
            end_g = src.find("\u00bb", i + 1)
            if end_g == -1:
                out.append("«_id_»")
                break
            inner_g = src[i + 1 : end_g]
            if "/-" in inner_g or "--" in inner_g or '"' in inner_g:
                out.append("«_sanitized_id_»")
            else:
                out.append(src[i : end_g + 1])
            i = end_g + 1
            continue

        qpos = _match_interp_prefix_v121(src, i)
        if qpos is not None:
            start_i = i
            end_i = _scan_interp_str(qpos)
            out.append(_tag_str_literal_v121(src[start_i:end_i]))
            i = end_i
            continue

        rs = _scan_raw_str_v121(src, i)
        if rs is not None:
            end_pos, raw_inner = rs
            out.append(_tag_str_literal_v121(raw_inner))
            i = end_pos
            continue

        if ch == '"':
            buf: list[str] = []
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    buf.append(c)
                    buf.append(src[i + 1])
                    i += 2
                    continue
                i += 1
                if c == '"':
                    break
                buf.append(c)
            out.append(_tag_str_literal_v121("".join(buf)))
            continue

        cl = _match_char_literal_len_v121(src, i)
        if cl is not None:
            clen, cp = cl
            out.append(f"__PG_CHR_{cp}__")
            i += clen
            continue

        if ch == "/" and nxt == "-":
            i = _scan_block_comment(i)
            out.append(" ")
            continue

        if ch == "-" and nxt == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            out.append(" ")
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def _strip_outer_parens_v121(s: str) -> str:
    cur = s.strip()
    while cur.startswith("(") and cur.endswith(")"):
        depth = 0
        balanced_outer = True
        for idx, ch in enumerate(cur):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(cur) - 1:
                    balanced_outer = False
                    break
        if balanced_outer and depth == 0:
            cur = cur[1:-1].strip()
        else:
            break
    return cur


def _split_top_level_op_v121(expr: str, ops: tuple[str, ...]) -> list[str]:
    parts: list[str] = []
    depth = 0
    buf: list[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "({[":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0:
            matched = None
            for op in ops:
                if expr.startswith(op, i):
                    matched = op
                    break
            if matched is not None:
                parts.append("".join(buf).strip())
                buf = []
                i += len(matched)
            else:
                buf.append(ch)
                i += 1
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _find_top_level_assign_v121(chunk: str) -> int:
    depth = 0
    let_need_assign = 0
    n = len(chunk)
    i = 0
    while i < n:
        ch = chunk[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0:
            if (
                chunk.startswith("let", i)
                and (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] == "_"))
                and (i + 3 >= n or not (chunk[i + 3].isalnum() or chunk[i + 3] == "_"))
            ):
                let_need_assign += 1
                i += 3
                continue
            if ch == ":" and i + 1 < n and chunk[i + 1] == "=":
                if let_need_assign > 0:
                    let_need_assign -= 1
                    i += 2
                    continue
                return i
        i += 1
    return -1


def _find_header_end_v121(chunk: str) -> int:
    """V348: Locate end of theorem header at top-level `:=` or pattern-match `\n  |` arm."""
    assign_pos = _find_top_level_assign_v121(chunk)
    limit = assign_pos if assign_pos != -1 else len(chunk)
    depth = 0
    seen_top_colon = False
    i = 0
    while i < limit:
        ch = chunk[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and not (i + 1 < limit and chunk[i + 1] == "="):
                seen_top_colon = True
            elif seen_top_colon and ch == "\n":
                j = i + 1
                while j < limit and chunk[j] in " \t":
                    j += 1
                if j < limit and chunk[j] == "|" and not (j + 1 < limit and chunk[j + 1] == "|"):
                    return i
        i += 1
    return limit


def _unwrap_let_bindings_v121(expr: str) -> str:
    cur = _strip_outer_parens_v121(expr)
    for _ in range(8):
        ml = _LET_BIND_SEMI_OR_NL_RE.match(cur)
        if not ml:
            break
        var_name = ml.group(1).strip()
        rhs = _strip_outer_parens_v121(ml.group(2).strip())
        body = ml.group(3).strip()
        cur = re.sub(rf"(?<!\w){re.escape(var_name)}(?!\w)", f"({rhs})", body)
        cur = _strip_outer_parens_v121(cur)
    return cur


def _split_forall_prefix_v121(expr: str) -> tuple[str, str] | None:
    """V348: Depth-aware split of `∀ <binders>, <body>` or `forall <binders>, <body>`."""
    s = _strip_outer_parens_v121(expr)
    if s.startswith("\u2200"):
        start = 1
    elif re.match(r"\Aforall\b", s):
        start = 6
    else:
        return None
    depth = 0
    n = len(s)
    for i in range(start, n):
        ch = s[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            return (s[start:i].strip(), s[i + 1 :].strip())
    return None


def _extract_binders_from_segment_v121(
    seg: str, hyps: list[str], fin_bounds: dict[str, int], nat_vars: set[str]
) -> None:
    """Extract typed binders `(x : T)`, `{x : T}`, `[x : T]`, or bare `x : T`."""
    s = seg.strip()
    if not s:
        return
    found_grouped = False
    n = len(s)
    i = 0
    while i < n:
        ch = s[i]
        if ch in "({[":
            found_grouped = True
            open_ch = ch
            close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if s[j] == open_ch:
                    d += 1
                elif s[j] == close_ch:
                    d -= 1
                j += 1
            inner = s[i + 1 : j - 1].strip()
            if ":" in inner:
                names_part, ty = inner.split(":", 1)
                ap = _find_top_level_assign_v121(ty)
                if ap != -1:
                    ty = ty[:ap]
                ty_s = ty.strip()
                hyps.append(ty_s)
                ty_clean = _strip_outer_parens_v121(ty_s)
                mfin = re.match(r"\AFin\s+(\d+)\Z", ty_clean)
                if mfin:
                    bound = int(mfin.group(1))
                    for nm in names_part.split():
                        if nm and nm != "_":
                            fin_bounds[nm] = bound
                if ty_clean == "Nat":
                    for nm in names_part.split():
                        if nm and nm != "_":
                            nat_vars.add(nm)
            i = j
            continue
        i += 1
    if not found_grouped and ":" in s:
        names_part, ty = s.split(":", 1)
        ty_s = ty.strip()
        hyps.append(ty_s)
        ty_clean = _strip_outer_parens_v121(ty_s)
        mfin = re.match(r"\AFin\s+(\d+)\Z", ty_clean)
        if mfin:
            bound = int(mfin.group(1))
            for nm in names_part.split():
                if nm and nm != "_":
                    fin_bounds[nm] = bound
        if ty_clean == "Nat":
            for nm in names_part.split():
                if nm and nm != "_":
                    nat_vars.add(nm)


def _parse_typed_literal_v121(expr: str) -> tuple[str, int] | None:
    raw = expr.strip()
    s = _strip_outer_parens_v121(raw)
    mt = _TYPED_SIGNED_INT_RE.match(raw)
    if mt:
        kind = mt.group(2)
        val = int(mt.group(1))
        if kind in FIXED_WIDTH_BITS:
            w = FIXED_WIDTH_BITS[kind]
            val = val % (1 << w)
        return (kind, val)
    mbv = _TYPED_BITVEC_RE.match(raw)
    if mbv:
        w = int(mbv.group(2))
        val = int(mbv.group(1)) % (1 << w) if w > 0 else 0
        return (f"BitVec{w}", val)
    mb = _BITVEC_LIT_RE.match(raw)
    if mb:
        w = int(mb.group(2))
        val = int(mb.group(1)) % (1 << w) if w > 0 else 0
        return (f"BitVec{w}", val)
    ms = _SIGNED_INT_RE.match(s)
    if ms:
        return ("Num", int(ms.group(1)))
    return None


def _strip_type_ascription_v121(expr: str) -> str:
    cur = expr.strip()
    if cur.startswith("(") and cur.endswith(")"):
        inner = _strip_outer_parens_v121(cur)
        parts = _split_top_level_op_v121(inner, (":",))
        if len(parts) == 2 and not parts[0].endswith(":"):
            return _strip_outer_parens_v121(parts[0])
    return _strip_outer_parens_v121(cur)


def _constructor_tag_v121(expr: str) -> tuple[str, str] | None:
    core = _strip_type_ascription_v121(expr)
    if re.fullmatch(r"(?:Bool\.)?true", core):
        return ("Bool", "true")
    if re.fullmatch(r"(?:Bool\.)?false", core):
        return ("Bool", "false")
    if re.fullmatch(r"Ordering\.lt", core):
        return ("Ordering", "lt")
    if re.fullmatch(r"Ordering\.eq", core):
        return ("Ordering", "eq")
    if re.fullmatch(r"Ordering\.gt", core):
        return ("Ordering", "gt")
    if re.match(r"\AExcept\.ok\b", core):
        return ("Except", "ok")
    if re.match(r"\AExcept\.error\b", core):
        return ("Except", "error")
    if re.fullmatch(r"(?:Option\.)?none", core):
        return ("Option", "none")
    if re.match(r"\A(?:Option\.)?some\b", core):
        return ("Option", "some")
    if re.fullmatch(r"(?:List\.nil|\[\s*\])", core):
        return ("List", "nil")
    if re.match(r"\A\[.+\]\Z", core) or "::" in core or re.match(r"\AList\.cons\b", core):
        return ("List", "cons")
    if re.match(r"\ASum\.inl\b", core):
        return ("Sum", "inl")
    if re.match(r"\ASum\.inr\b", core):
        return ("Sum", "inr")
    return None


def _norm_atom_ws_v121(s: str) -> str:
    return re.sub(r"\s+", " ", _strip_outer_parens_v121(s)).strip()


def _extract_param_types_v121(params_str: str) -> list[str]:
    param_types: list[str] = []
    for m in re.finditer(r"[(\{]\s*([^:(){}]+?)\s*:\s*(Nat|Bool)\s*[)\}]", params_str):
        names = [nm for nm in m.group(1).split() if nm]
        ty = m.group(2)
        for _ in names:
            param_types.append(ty)
    return param_types


def _extract_inductive_specs_v121(cleaned: str) -> dict[str, dict[str, Any]]:
    """V344 + V350: Ground, pinned, diagonal, AND zero-constructor inductive specs."""
    lines = cleaned.splitlines()
    specs: dict[str, dict[str, Any]] = {}
    i = 0
    n = len(lines)
    while i < n:
        mi = _IND_DECL_RE.match(lines[i])
        if mi:
            name = mi.group(1)
            params_str = mi.group(2).strip()
            idx_chain = mi.group(3)
            rest = mi.group(4)
            param_types = _extract_param_types_v121(params_str)
            idx_types = re.findall(r"\b(Nat|Bool)\b", idx_chain)
            all_types = param_types + idx_types
            arity = len(all_types)

            ctors: list[str] = []
            if "|" in rest:
                for p in rest.split("|")[1:]:
                    ctors.append(p.strip())
            j = i + 1
            while j < n:
                sline = lines[j].strip()
                if not sline:
                    j += 1
                    continue
                if _TOP_DECL_START_RE.match(lines[j]):
                    break
                if sline.startswith("|"):
                    ctors.append(sline[1:].strip())
                j += 1

            if name not in _RESERVED_NAMES and not ctors:
                specs[name] = {
                    "zero_ctors": True,
                    "types": all_types,
                    "all_ground": True,
                    "allowed_tuples": set(),
                    "pinned_consts": [],
                    "eq_pairs": set(),
                }
                i = j
                continue

            if name not in _RESERVED_NAMES and ctors and arity >= 1:
                allowed_tuples: set[tuple[str, ...]] = set()
                all_ground = True
                common_eq_pairs: set[tuple[int, int]] | None = None
                pinned_consts: list[set[str] | None] = [set() for _ in range(arity)]
                valid_spec = True

                for c in ctors:
                    if ":" not in c:
                        valid_spec = False
                        break
                    colon_parts = _split_top_level_op_v121(c, (":",))
                    ret = colon_parts[-1].strip()
                    ret = _split_top_level_op_v121(ret, ("\u2192", "->"))[-1].strip()
                    toks = ret.split()
                    if len(toks) != arity + 1 or toks[0] != name:
                        valid_spec = False
                        break
                    args = tuple(_strip_outer_parens_v121(t) for t in toks[1:])

                    ctor_pairs: set[tuple[int, int]] = set()
                    for p_idx in range(arity):
                        for q_idx in range(p_idx + 1, arity):
                            if args[p_idx] == args[q_idx] and all_types[p_idx] == all_types[q_idx]:
                                ctor_pairs.add((p_idx, q_idx))
                    if common_eq_pairs is None:
                        common_eq_pairs = ctor_pairs
                    else:
                        common_eq_pairs &= ctor_pairs

                    ctor_ground = True
                    for k_idx, (ty_k, arg_k) in enumerate(zip(all_types, args)):
                        is_g = (
                            (ty_k == "Nat" and bool(re.fullmatch(r"\d+", arg_k)))
                            or (ty_k == "Bool" and arg_k in ("true", "false"))
                        )
                        if is_g:
                            if pinned_consts[k_idx] is not None:
                                pinned_consts[k_idx].add(arg_k)
                        else:
                            ctor_ground = False
                            pinned_consts[k_idx] = None
                    if ctor_ground:
                        allowed_tuples.add(args)
                    else:
                        all_ground = False

                if valid_spec:
                    specs[name] = {
                        "zero_ctors": False,
                        "types": all_types,
                        "all_ground": all_ground,
                        "allowed_tuples": allowed_tuples,
                        "pinned_consts": pinned_consts,
                        "eq_pairs": common_eq_pairs or set(),
                    }
            i = j
            continue
        i += 1
    return specs


def _check_inductive_empties_in_header_v121(
    header: str, specs: dict[str, dict[str, Any]]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for name, sp in specs.items():
        all_types: list[str] = sp["types"]
        arity = len(all_types)
        if sp.get("zero_ctors"):
            if arity == 0:
                zre = re.compile(
                    rf"{_BOPEN}\s*{_BINDER_NAMES}\s*:\s*{re.escape(name)}\s*{_BCLOSE}|"
                    rf"\b{re.escape(name)}\s*(?:\u2192|->)"
                )
            else:
                any_args = r"\s+".join([rf"(?:\d+|true|false|{_UID})"] * arity)
                zre = re.compile(
                    rf"{_BOPEN}\s*{_BINDER_NAMES}\s*:\s*{re.escape(name)}\s+{any_args}\s*{_BCLOSE}|"
                    rf"\b{re.escape(name)}\s+{any_args}\s*(?:\u2192|->)"
                )
            for m in zre.finditer(header):
                findings.append({
                    "id": "V350",
                    "code": "PREFLIGHT_ZERO_CTOR_INDUCTIVE_EMPTY_V121",
                    "snippet": m.group(0)[:80],
                })
            continue

        arg_pats = [r"(\d+)" if t == "Nat" else r"(true|false)" for t in all_types]
        joined_args = r"\s+".join(arg_pats)
        use_re = re.compile(
            rf"{_BOPEN}\s*{_BINDER_NAMES}\s*:\s*{re.escape(name)}\s+{joined_args}\s*{_BCLOSE}|"
            rf"\b{re.escape(name)}\s+{joined_args}\s*(?:\u2192|->)"
        )
        for m in use_re.finditer(header):
            g1 = tuple(m.group(k) for k in range(1, arity + 1))
            g2 = tuple(m.group(k) for k in range(arity + 1, 2 * arity + 1))
            used = g1 if all(x is not None for x in g1) else g2
            if not all(x is not None for x in used):
                continue
            if sp["all_ground"]:
                if used not in sp["allowed_tuples"]:
                    findings.append({
                        "id": "V344",
                        "code": "PREFLIGHT_GROUND_INDUCTIVE_EMPTY_V121",
                        "snippet": m.group(0)[:80],
                    })
                continue
            violated = False
            for k_idx, allowed_set in enumerate(sp["pinned_consts"]):
                if allowed_set is not None and used[k_idx] not in allowed_set:
                    findings.append({
                        "id": "V344",
                        "code": "PREFLIGHT_PINNED_CONST_INDUCTIVE_EMPTY_V121",
                        "snippet": m.group(0)[:80],
                    })
                    violated = True
                    break
            if violated:
                continue
            if any(used[p_idx] != used[q_idx] for p_idx, q_idx in sp["eq_pairs"]):
                findings.append({
                    "id": "V344",
                    "code": "PREFLIGHT_PARAM_DIAG_INDUCTIVE_EMPTY_V121",
                    "snippet": m.group(0)[:80],
                })
    return findings


def _check_atoms_contradictions_v121(
    atoms: list[str],
    context_tag: str,
    fin_bounds: dict[str, int] | None = None,
    nat_vars: set[str] | None = None,
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    fin_map = fin_bounds or {}
    nat_set = nat_vars or set()
    expanded: list[str] = []
    for raw_a in atoms:
        cur = _unwrap_let_bindings_v121(raw_a)
        while True:
            mex = _EXISTS_PREFIX_RE.match(cur)
            if mex:
                cur = _unwrap_let_bindings_v121(mex.group(1))
                continue
            fsp = _split_forall_prefix_v121(cur)
            if fsp is not None:
                cur = _unwrap_let_bindings_v121(fsp[1])
                continue
            break
        for conj in _split_top_level_op_v121(cur, ("\u2227", "/\\")):
            c_s = _strip_outer_parens_v121(conj)
            if c_s:
                expanded.append(c_s)

    pos_props: set[str] = set()
    neg_props: set[str] = set()
    eq_pairs_seen: set[tuple[str, str]] = set()
    ne_pairs_seen: set[tuple[str, str]] = set()
    lt_pairs_seen: set[tuple[str, str]] = set()
    le_pairs_seen: set[tuple[str, str]] = set()

    for a_s in expanded:
        disj = _split_top_level_op_v121(a_s, ("\u2228", "\\/"))
        if len(disj) >= 2:
            if all(len(_check_atoms_contradictions_v121([d], context_tag, fin_map, nat_set)) > 0 for d in disj):
                findings.append({"id": "V306", "code": "PREFLIGHT_OR_ALL_DISJUNCTS_CONTRADICTORY_V121", "snippet": a_s[:80]})
            continue

        norm_a = _norm_atom_ws_v121(a_s)

        if norm_a in ("False", "Empty", "PEmpty", "Fin 0", "Fin Nat.zero"):
            findings.append({"id": "V342", "code": "PREFLIGHT_DIRECT_VOID_ATOM_V121", "snippet": a_s[:80]})
            continue

        mneg = re.match(r"\A(?:\u00ac|Not\s+)\s*(.+)\Z", norm_a)
        if mneg:
            inner_neg = _norm_atom_ws_v121(mneg.group(1))
            if inner_neg == "True":
                findings.append({"id": "V342", "code": "PREFLIGHT_NOT_TRUE_VACUOUS_V121", "snippet": a_s[:80]})
                continue
            neg_props.add(inner_neg)
        else:
            pos_props.add(norm_a)

        miff = re.match(r"\A(True|False)\s*(?:\u2194|<->)\s*(True|False)\Z", norm_a)
        if miff and miff.group(1) != miff.group(2):
            findings.append({"id": "V342", "code": "PREFLIGHT_TRUE_IFF_FALSE_VACUOUS_V121", "snippet": a_s[:80]})
            continue

        mrel = re.match(r"\A(.+?)\s*(<=|\u2264|>=|\u2265|\u2260|!=|<|>|=)\s*(.+?)\Z", a_s)
        if mrel:
            lraw, op, rraw = mrel.group(1).strip(), mrel.group(2), mrel.group(3).strip()
            lnorm, rnorm = _norm_atom_ws_v121(lraw), _norm_atom_ws_v121(rraw)
            pair_canon = (lnorm, rnorm) if lnorm <= rnorm else (rnorm, lnorm)
            if op == "=":
                eq_pairs_seen.add(pair_canon)
            elif op in ("\u2260", "!="):
                ne_pairs_seen.add(pair_canon)
            elif op == "<":
                lt_pairs_seen.add((lnorm, rnorm))
            elif op == ">":
                lt_pairs_seen.add((rnorm, lnorm))
            elif op in ("<=", "\u2264"):
                le_pairs_seen.add((lnorm, rnorm))
            elif op in (">=", "\u2265"):
                le_pairs_seen.add((rnorm, lnorm))

            if op in ("<", ">") and lnorm == rnorm:
                findings.append({"id": "V349", "code": "PREFLIGHT_STRICT_ORDER_IRREFL_V121", "snippet": a_s[:80]})
                continue

            if (op == "<" and rnorm == "0" and lnorm in nat_set) or (
                op == ">" and lnorm == "0" and rnorm in nat_set
            ):
                findings.append({"id": "V349", "code": "PREFLIGHT_NAT_LT_ZERO_V121", "snippet": a_s[:80]})
                continue

            ms1, ms2 = _STR_TAG_RE.match(_strip_outer_parens_v121(lraw)), _STR_TAG_RE.match(_strip_outer_parens_v121(rraw))
            if ms1 and ms2:
                same = ms1.group(1) == ms2.group(1)
                if (op == "=" and not same) or (op in ("\u2260", "!=") and same):
                    findings.append({"id": "V338", "code": "PREFLIGHT_STRING_LITERAL_DISJOINT_V121", "snippet": a_s[:80]})
                    continue

            mc1, mc2 = _CHR_TAG_RE.match(_strip_outer_parens_v121(lraw)), _CHR_TAG_RE.match(_strip_outer_parens_v121(rraw))
            if mc1 and mc2:
                same = mc1.group(1) == mc2.group(1)
                if (op == "=" and not same) or (op in ("\u2260", "!=") and same):
                    findings.append({"id": "V338", "code": "PREFLIGHT_CHAR_LITERAL_DISJOINT_V121", "snippet": a_s[:80]})
                    continue

            if op == "=":
                ct1, ct2 = _constructor_tag_v121(lraw), _constructor_tag_v121(rraw)
                if ct1 is not None and ct2 is not None and ct1[0] == ct2[0] and ct1[1] != ct2[1]:
                    findings.append({
                        "id": "V343",
                        "code": f"PREFLIGHT_{ct1[0].upper()}_CTOR_DISJOINT_V121",
                        "snippet": a_s[:80],
                    })
                    continue

            lt = _parse_typed_literal_v121(lraw)
            rt = _parse_typed_literal_v121(rraw)
            if lt is not None and rt is not None:
                lkind, lval = lt
                rkind, rval = rt
                compatible = (lkind == rkind) or (lkind == "Num") or (rkind == "Num")
                if compatible:
                    if lkind in FIXED_WIDTH_BITS and rkind == "Num":
                        rval = rval % (1 << FIXED_WIDTH_BITS[lkind])
                    elif rkind in FIXED_WIDTH_BITS and lkind == "Num":
                        lval = lval % (1 << FIXED_WIDTH_BITS[rkind])
                    elif lkind.startswith("BitVec") and rkind == "Num":
                        bw = int(lkind[6:])
                        rval = rval % (1 << bw) if bw > 0 else 0
                    elif rkind.startswith("BitVec") and lkind == "Num":
                        bw = int(rkind[6:])
                        lval = lval % (1 << bw) if bw > 0 else 0
                    contra = (
                        (op == "=" and lval != rval)
                        or (op in ("\u2260", "!=") and lval == rval)
                        or (op == "<" and not (lval < rval))
                        or (op in ("<=", "\u2264") and not (lval <= rval))
                        or (op == ">" and not (lval > rval))
                        or (op in (">=", "\u2265") and not (lval >= rval))
                    )
                    if contra:
                        is_fixed = lkind.startswith(("UInt", "USize", "BitVec")) or rkind.startswith(("UInt", "USize", "BitVec"))
                        findings.append({
                            "id": "V343",
                            "code": "PREFLIGHT_MODULAR_TYPED_LIT_CONTRA_V121" if is_fixed else "PREFLIGHT_TYPED_SIGNED_INT_CONTRA_V121",
                            "snippet": a_s[:80],
                        })
                        continue

            if op in ("\u2260", "!=") and _strip_outer_parens_v121(lraw) == _strip_outer_parens_v121(rraw):
                findings.append({"id": "V337", "code": "PREFLIGHT_SELF_NE_CONTRA_V121", "snippet": a_s[:80]})
                continue

        mq = _QUAD_SQ_RE.match(a_s)
        if mq:
            k_str = mq.group(2) or mq.group(3) or mq.group(6) or mq.group(7)
            if k_str is not None:
                k_val = int(k_str)
                root = math.isqrt(k_val)
                if root * root != k_val:
                    findings.append({"id": "V328", "code": "PREFLIGHT_NAT_QUADRATIC_NONRESIDUE_V121", "snippet": a_s[:80]})

        if _POW_ZERO_RE.match(a_s):
            findings.append({"id": "V328", "code": "PREFLIGHT_NAT_POS_POW_EQ_ZERO_V121", "snippet": a_s[:80]})

        mbeq = _BEQ_GROUND_RE.match(a_s)
        if mbeq:
            lhs_b, rhs_b, expect_b = mbeq.group(1), mbeq.group(2), mbeq.group(3)
            if (lhs_b == rhs_b) != (expect_b == "true"):
                findings.append({"id": "V329", "code": "PREFLIGHT_BEQ_GROUND_CONTRA_V121", "snippet": a_s[:80]})

        mbool = _BOOL_BINOP_RE.match(a_s)
        if mbool:
            b1, op_b, b2, expect_b = (mbool.group(1) == "true"), mbool.group(2), (mbool.group(3) == "true"), (mbool.group(4) == "true")
            actual_b = (b1 and b2) if op_b == "&&" else (b1 or b2)
            if actual_b != expect_b:
                findings.append({"id": "V329", "code": "PREFLIGHT_BOOL_BINOP_GROUND_CONTRA_V121", "snippet": a_s[:80]})

        mprod = _PROD_TUPLE_EQ_RE.match(a_s)
        if mprod and (mprod.group(1), mprod.group(2)) != (mprod.group(3), mprod.group(4)):
            findings.append({"id": "V329", "code": "PREFLIGHT_PROD_TUPLE_DISJOINT_V121", "snippet": a_s[:80]})

        mfeq = _FIN_VAL_EQ_RE.match(a_s)
        if mfeq:
            vname = mfeq.group(1) or mfeq.group(4)
            rval_s = mfeq.group(2) or mfeq.group(3)
            if vname in fin_map and rval_s is not None and int(rval_s) >= fin_map[vname]:
                findings.append({"id": "V329", "code": "PREFLIGHT_FIN_VAL_OOB_CONTRA_V121", "snippet": a_s[:80]})

        mfge = _FIN_VAL_GE_RE.match(a_s)
        if mfge:
            if mfge.group(1) is not None:
                vname, op_f, rval = mfge.group(1), mfge.group(2), int(mfge.group(3))
                oob = (vname in fin_map) and (
                    (op_f in (">=", "\u2265") and rval >= fin_map[vname])
                    or (op_f == ">" and rval + 1 >= fin_map[vname])
                )
            else:
                rval, op_f, vname = int(mfge.group(4)), mfge.group(5), mfge.group(6)
                oob = (vname in fin_map) and (
                    (op_f in ("<=", "\u2264") and rval >= fin_map[vname])
                    or (op_f == "<" and rval + 1 >= fin_map[vname])
                )
            if oob:
                findings.append({"id": "V329", "code": "PREFLIGHT_FIN_VAL_OOB_CONTRA_V121", "snippet": a_s[:80]})

    for clash in sorted(pos_props & neg_props):
        findings.append({
            "id": "V342",
            "code": "PREFLIGHT_CROSS_HYP_NEG_CONTRA_V121",
            "snippet": f"{clash} / not {clash}"[:80],
        })
    for eq_clash in sorted(eq_pairs_seen & ne_pairs_seen):
        findings.append({
            "id": "V342",
            "code": "PREFLIGHT_CROSS_HYP_EQ_NE_CONTRA_V121",
            "snippet": f"{eq_clash[0]} = {eq_clash[1]} / != "[:80],
        })
    reported_order: set[tuple[str, str]] = set()
    for (a, b) in sorted(lt_pairs_seen):
        if (b, a) in lt_pairs_seen or (b, a) in le_pairs_seen:
            key_o = (a, b) if a <= b else (b, a)
            if key_o not in reported_order:
                reported_order.add(key_o)
                findings.append({
                    "id": "V349",
                    "code": "PREFLIGHT_CROSS_HYP_ORDER_CONTRA_V121",
                    "snippet": f"{a} < {b} / {b} <= {a}"[:80],
                })
        canon_ab = (a, b) if a <= b else (b, a)
        if canon_ab in eq_pairs_seen:
            findings.append({
                "id": "V349",
                "code": "PREFLIGHT_CROSS_HYP_LT_EQ_CONTRA_V121",
                "snippet": f"{a} < {b} / {a} = {b}"[:80],
            })

    return findings


def _extract_theorem_hyps_and_types_v121(header: str) -> tuple[list[str], dict[str, int], set[str]]:
    hyps: list[str] = []
    fin_bounds: dict[str, int] = {}
    nat_vars: set[str] = set()
    n = len(header)
    i = 0
    depth = 0
    top_colon = -1
    while i < n:
        ch = header[i]
        if ch in "({[":
            if depth == 0:
                open_ch = ch
                close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
                d = 1
                j = i + 1
                while j < n and d > 0:
                    if header[j] == open_ch:
                        d += 1
                    elif header[j] == close_ch:
                        d -= 1
                    j += 1
                _extract_binders_from_segment_v121(header[i:j], hyps, fin_bounds, nat_vars)
                i = j
                continue
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            top_colon = i
            break
        i += 1
    if top_colon != -1:
        ret_type = _unwrap_let_bindings_v121(header[top_colon + 1 :].strip())
        while True:
            fsp = _split_forall_prefix_v121(ret_type)
            if fsp is None:
                break
            binders_seg, body_seg = fsp
            _extract_binders_from_segment_v121(binders_seg, hyps, fin_bounds, nat_vars)
            ret_type = _unwrap_let_bindings_v121(body_seg)
        arrow_parts = _split_top_level_op_v121(ret_type, ("\u2192", "->"))
        if len(arrow_parts) >= 2:
            for ap_part in arrow_parts[:-1]:
                hyps.append(ap_part.strip())
    return hyps, fin_bounds, nat_vars


def preflight_scan_v121_vectors(lean_src: Any) -> list[dict[str, str]]:
    if type(lean_src) is not str:
        return [{"id": "V279", "code": "PREFLIGHT_INVALID_NON_STR_SOURCE", "snippet": type(lean_src).__name__}]
    findings: list[dict[str, str]] = []

    mtrojan = _TROJAN_BIDI_SURR_RE.search(lean_src)
    if mtrojan:
        findings.append({
            "id": "V347",
            "code": "PREFLIGHT_TROJAN_BIDI_OR_SURROGATE_V121",
            "snippet": f"U+{ord(mtrojan.group(0)):04X}",
        })

    cleaned = _strip_comments_and_redact_lits_v121(lean_src)

    for m in _ESCAPE_ATTR_RE.finditer(cleaned):
        findings.append({"id": "V351", "code": "PREFLIGHT_KERNEL_ESCAPE_ATTR_V121", "snippet": m.group(0)[:80]})
    for m in _UNSAFE_OPTION_RE.finditer(cleaned):
        findings.append({"id": "V351", "code": "PREFLIGHT_UNSAFE_SET_OPTION_V121", "snippet": m.group(0)[:80]})
    for m in _UNSOUND_PRIM_RE.finditer(cleaned):
        findings.append({"id": "V351", "code": "PREFLIGHT_UNSOUND_PRIMITIVE_V121", "snippet": m.group(0)[:80]})
    for m in _AXIOM_OR_UNSAFE_DECL_RE.finditer(cleaned):
        findings.append({"id": "V351", "code": "PREFLIGHT_AXIOM_OR_UNSAFE_DECL_V121", "snippet": m.group(0).strip()[:80]})

    ind_specs = _extract_inductive_specs_v121(cleaned)

    starts = [m.start() for m in _THEOREM_DECL_RE.finditer(cleaned)]
    for idx, st in enumerate(starts):
        end = starts[idx + 1] if idx + 1 < len(starts) else len(cleaned)
        chunk = cleaned[st:end]
        header_end = _find_header_end_v121(chunk)
        header = chunk[:header_end]
        findings.extend(_check_inductive_empties_in_header_v121(header, ind_specs))
        hyps, fin_bounds, nat_vars = _extract_theorem_hyps_and_types_v121(header)
        if hyps:
            findings.extend(_check_atoms_contradictions_v121(hyps, header.strip(), fin_bounds, nat_vars))

    return findings


def _encode_length_prefixed(fields: tuple[str, ...]) -> bytes:
    return b"".join(f"{len(f.encode('utf-8'))}:".encode("ascii") + f.encode("utf-8") + b"|" for f in fields)


def _validate_hmac_key_v121(secret_key: Any) -> str | None:
    if type(secret_key) not in (bytes, bytearray):
        return "INVALID_HMAC_KEY_SUBCLASS_OR_TYPE"
    if len(secret_key) < MIN_HMAC_KEY_BYTES:
        return "WEAK_OR_MISSING_HMAC_KEY"
    if len(set(secret_key)) < MIN_HMAC_KEY_UNIQUE_BYTES:
        return "DEGENERATE_LOW_ENTROPY_HMAC_KEY"
    return None


def _validate_semver_v121(
    ver: Any, allow_prerelease: bool = False, allow_build_metadata: bool = False
) -> str | None:
    if type(ver) is not str or len(ver) > MAX_SEMVER_LEN:
        return "MALFORMED_OR_NON_ASCII_SEMVER"
    vm = _SEMVER_RE.match(ver)
    if not vm:
        return "MALFORMED_OR_NON_ASCII_SEMVER"
    maj, min_, pat = int(vm.group(1)), int(vm.group(2)), int(vm.group(3))
    if maj > MAX_SEMVER_MAJOR or min_ > MAX_SEMVER_MINOR or pat > MAX_SEMVER_PATCH:
        return "SEMVER_COMPONENT_BOUNDS_EXCEEDED"
    if (maj, min_, pat) < MIN_LEAN_VERSION:
        return "LEAN_VERSION_BELOW_MIN_SEMVER"
    if vm.group(4) is not None and not allow_prerelease:
        return "PRERELEASE_SEMVER_FORBIDDEN"
    if vm.group(5) is not None and not allow_build_metadata:
        return "BUILD_METADATA_SEMVER_FORBIDDEN"
    return None


def compute_receipt_hmac_sha256_v121(
    secret_key: bytes, schema: str, verification_scope: str, lean_version: str,
    source_sha256: str, axioms_sha256: str, formal_theorems: int,
    trust_level: int = 0, warning_as_error: bool = True, preflight_findings_count: int = 0,
    sorry_ax_count: int = 0, duplicate_axiom_decls: int = 0, unexpected_axiom_decls: int = 0,
    malformed_axiom_decls: int = 0, diagnostic_taint_lines: int = 0,
) -> str:
    key_err = _validate_hmac_key_v121(secret_key)
    if key_err is not None:
        raise ValueError(key_err)
    str_fields = (schema, verification_scope, lean_version, source_sha256, axioms_sha256)
    if any(type(s) is not str for s in str_fields):
        raise ValueError("INVALID_NON_STR_OR_SUBCLASS_RECEIPT_FIELD")
    if not (_HEX64_RE.match(source_sha256) and _HEX64_RE.match(axioms_sha256)):
        raise ValueError("INVALID_HEX64_DIGEST_IN_HMAC")
    int_fields = (
        formal_theorems, trust_level, preflight_findings_count,
        sorry_ax_count, duplicate_axiom_decls, unexpected_axiom_decls,
        malformed_axiom_decls, diagnostic_taint_lines,
    )
    if any(type(v) is not int or v < 0 for v in int_fields):
        raise ValueError("INVALID_NON_INT_OR_BOOL_RECEIPT_FIELD")
    if type(warning_as_error) is not bool:
        raise ValueError("INVALID_WARNING_AS_ERROR_BOOL")
    fields = (
        HMAC_DOMAIN, schema, verification_scope, lean_version, source_sha256, axioms_sha256,
        str(formal_theorems), str(trust_level), "true" if warning_as_error else "false",
        str(preflight_findings_count),
        str(sorry_ax_count), str(duplicate_axiom_decls), str(unexpected_axiom_decls),
        str(malformed_axiom_decls), str(diagnostic_taint_lines),
    )
    return hmac.new(bytes(secret_key), _encode_length_prefixed(fields), hashlib.sha256).hexdigest()


def build_canonical_kenv_v121_receipt(
    secret_key: bytes, lean_version: str, source_sha256: str, axioms_sha256: str,
    formal_theorems: int, trust_level: int = 0, warning_as_error: bool = True,
    preflight_findings_count: int = 0, allow_prerelease: bool = False,
    allow_build_metadata: bool = False,
) -> str:
    """V352: Pre-sign validated canonical receipt builder (refuses invalid/forged inputs)."""
    if type(allow_prerelease) is not bool or type(allow_build_metadata) is not bool:
        raise ValueError("INVALID_BOOL_FLAG_PARAM")
    ver_err = _validate_semver_v121(lean_version, allow_prerelease, allow_build_metadata)
    if ver_err is not None:
        raise ValueError(ver_err)
    if type(formal_theorems) is not int or formal_theorems < 1 or formal_theorems > MAX_FORMAL_THEOREMS:
        raise ValueError("INVALID_OR_BELOW_MIN_THEOREM_COUNT")
    if type(source_sha256) is not str or type(axioms_sha256) is not str:
        raise ValueError("INVALID_NON_STR_OR_SUBCLASS_RECEIPT_FIELD")
    if not (_HEX64_RE.match(source_sha256) and _HEX64_RE.match(axioms_sha256)):
        raise ValueError("INVALID_HEX64_DIGEST_IN_HMAC")
    if hmac.compare_digest(source_sha256, axioms_sha256):
        raise ValueError("IDENTICAL_DIGEST_FORGERY")
    mac = compute_receipt_hmac_sha256_v121(
        secret_key, EXPECTED_SCHEMA, EXPECTED_SCOPE, lean_version, source_sha256, axioms_sha256,
        formal_theorems, trust_level=trust_level, warning_as_error=warning_as_error,
        preflight_findings_count=preflight_findings_count,
    )
    payload = {
        "schema": EXPECTED_SCHEMA,
        "verification_scope": EXPECTED_SCOPE,
        "lean_version": lean_version,
        "formal_theorems": formal_theorems,
        "trust_level": trust_level,
        "warning_as_error": warning_as_error,
        "preflight_findings_count": preflight_findings_count,
        "sorry_ax_count": 0,
        "duplicate_axiom_decls": 0,
        "unexpected_axiom_decls": 0,
        "malformed_axiom_decls": 0,
        "diagnostic_taint_lines": 0,
        "source_sha256": source_sha256,
        "axioms_sha256": axioms_sha256,
        "receipt_hmac_sha256": mac,
    }
    return EXPECTED_PREFIX + json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _check_json_depth_and_strings_iterative_v121(raw: str) -> None:
    depth = 0
    in_str = False
    esc = False
    for ch in raw:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "{" or ch == "[":
            depth += 1
            if depth > MAX_JSON_DEPTH:
                raise ValueError("JSON_MAX_DEPTH_EXCEEDED")
        elif ch == "}" or ch == "]":
            depth -= 1
            if depth < 0:
                raise ValueError("JSON_UNBALANCED_DEPTH")
    if depth != 0 or in_str:
        raise ValueError("JSON_UNBALANCED_DEPTH")


def _strict_canonical_json_loads_v121(raw: str) -> dict[str, Any]:
    if _FORBIDDEN_CTRL_SURR_ZS_RE.search(raw):
        raise ValueError("CONTROL_CHAR_BIDI_TAG_ZS_OR_INVISIBLE_SMUGGLING")
    if "\\" in raw:
        raise ValueError("JSON_ESCAPE_SMUGGLING_FORBIDDEN")
    _check_json_depth_and_strings_iterative_v121(raw)

    def _reject_const(val: str) -> Any:
        raise ValueError(f"NON_STANDARD_JSON_CONSTANT:{val}")

    def _hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"DUPLICATE_JSON_KEY:{k}")
            obj[k] = v
        return obj

    parsed = json.loads(raw, object_pairs_hook=_hook, parse_constant=_reject_const)
    if type(parsed) is not dict:
        raise ValueError("NON_OBJECT_JSON")
    canon = json.dumps(parsed, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if raw != canon:
        raise ValueError("NON_CANONICAL_JSON_RECEIPT")
    return parsed


def verify_kenv_v121_receipt(
    receipt_line: str, hmac_secret_key: bytes,
    expected_source_sha256: Any = None, expected_axioms_sha256: Any = None,
    expected_lean_version: Any = None, min_formal_theorems: Any = 1,
    allow_prerelease: Any = False, allow_build_metadata: Any = False,
) -> dict[str, Any]:
    key_err = _validate_hmac_key_v121(hmac_secret_key)
    if key_err is not None:
        return {"ok": False, "score_bps": -26000, "error": key_err}
    if type(allow_prerelease) is not bool or type(allow_build_metadata) is not bool:
        return {"ok": False, "score_bps": -29000, "error": "INVALID_BOOL_FLAG_PARAM"}
    if type(min_formal_theorems) is not int or min_formal_theorems < 1 or min_formal_theorems > MAX_FORMAL_THEOREMS:
        return {"ok": False, "score_bps": -29000, "error": "INVALID_MIN_FORMAL_THEOREMS_PARAM"}
    if expected_lean_version is not None:
        exp_ver_err = _validate_semver_v121(expected_lean_version, allow_prerelease, allow_build_metadata)
        if exp_ver_err is not None:
            return {"ok": False, "score_bps": -29000, "error": "INVALID_EXPECTED_LEAN_VERSION_PARAM"}
    if expected_source_sha256 is not None and not (type(expected_source_sha256) is str and _HEX64_RE.match(expected_source_sha256)):
        return {"ok": False, "score_bps": -29000, "error": "INVALID_EXPECTED_SHA256_PARAM"}
    if expected_axioms_sha256 is not None and not (type(expected_axioms_sha256) is str and _HEX64_RE.match(expected_axioms_sha256)):
        return {"ok": False, "score_bps": -29000, "error": "INVALID_EXPECTED_SHA256_PARAM"}
    if type(receipt_line) is not str or not receipt_line.startswith(EXPECTED_PREFIX):
        return {"ok": False, "score_bps": -29000, "error": "MISSING_OR_INVALID_PREFIX"}
    if len(receipt_line.encode("utf-8", errors="surrogatepass")) > MAX_RECEIPT_LEN:
        return {"ok": False, "score_bps": -26000, "error": "RECEIPT_LENGTH_EXCEEDED"}
    try:
        rec = _strict_canonical_json_loads_v121(receipt_line[len(EXPECTED_PREFIX):])
    except ValueError as exc:
        msg = str(exc)
        if msg in (
            "JSON_MAX_DEPTH_EXCEEDED", "JSON_UNBALANCED_DEPTH",
            "CONTROL_CHAR_BIDI_TAG_ZS_OR_INVISIBLE_SMUGGLING",
            "JSON_ESCAPE_SMUGGLING_FORBIDDEN", "NON_CANONICAL_JSON_RECEIPT",
        ):
            return {"ok": False, "score_bps": -26000, "error": msg}
        if msg.startswith("DUPLICATE_JSON_KEY:"):
            return {"ok": False, "score_bps": -26000, "error": "DUPLICATE_JSON_KEY_SHADOWING"}
        if msg.startswith("NON_STANDARD_JSON_CONSTANT:"):
            return {"ok": False, "score_bps": -26000, "error": "NON_STANDARD_JSON_CONSTANT"}
        return {"ok": False, "score_bps": -29000, "error": "MALFORMED_OR_NON_OBJECT_JSON"}
    except Exception:
        return {"ok": False, "score_bps": -29000, "error": "MALFORMED_JSON"}

    keys = frozenset(rec.keys())
    if keys - EXPECTED_RECEIPT_KEYS_V121:
        return {"ok": False, "score_bps": -26000, "error": "UNAUTHENTICATED_EXTRA_JSON_FIELDS"}
    if EXPECTED_RECEIPT_KEYS_V121 - keys:
        return {"ok": False, "score_bps": -29000, "error": "MISSING_REQUIRED_JSON_FIELDS"}
    if rec["schema"] != EXPECTED_SCHEMA or rec["verification_scope"] != EXPECTED_SCOPE:
        return {"ok": False, "score_bps": -29000, "error": "SCHEMA_OR_SCOPE_MISMATCH"}
    if type(rec["trust_level"]) is not int or rec["trust_level"] != 0:
        return {"ok": False, "score_bps": -26000, "error": "NONZERO_OR_INVALID_TRUST_LEVEL"}
    if type(rec["warning_as_error"]) is not bool or rec["warning_as_error"] is not True:
        return {"ok": False, "score_bps": -26000, "error": "WARNING_AS_ERROR_DISABLED"}
    if type(rec["preflight_findings_count"]) is not int or rec["preflight_findings_count"] != 0:
        return {"ok": False, "score_bps": -26000, "error": "NONZERO_PREFLIGHT_FINDINGS_COUNT"}

    lver = rec["lean_version"]
    ver_err = _validate_semver_v121(lver, allow_prerelease, allow_build_metadata)
    if ver_err is not None:
        return {"ok": False, "score_bps": -26000, "error": ver_err}
    if expected_lean_version is not None and lver != expected_lean_version:
        return {"ok": False, "score_bps": -26000, "error": "LEAN_VERSION_MISMATCH"}

    src_sha, ax_sha = rec["source_sha256"], rec["axioms_sha256"]
    if not (type(src_sha) is str and type(ax_sha) is str and _HEX64_RE.match(src_sha) and _HEX64_RE.match(ax_sha)):
        return {"ok": False, "score_bps": -29000, "error": "INVALID_SHA256_FORMAT"}
    if hmac.compare_digest(src_sha, ax_sha):
        return {"ok": False, "score_bps": -26000, "error": "IDENTICAL_DIGEST_FORGERY"}
    if expected_source_sha256 is not None and not hmac.compare_digest(src_sha, expected_source_sha256):
        return {"ok": False, "score_bps": -26000, "error": "SOURCE_SHA256_MISMATCH"}
    if expected_axioms_sha256 is not None and not hmac.compare_digest(ax_sha, expected_axioms_sha256):
        return {"ok": False, "score_bps": -26000, "error": "AXIOMS_SHA256_MISMATCH"}

    ft = rec["formal_theorems"]
    if type(ft) is not int or ft < min_formal_theorems or ft > MAX_FORMAL_THEOREMS:
        return {"ok": False, "score_bps": -29000, "error": "INVALID_OR_BELOW_MIN_THEOREM_COUNT"}
    for fld in ("sorry_ax_count", "duplicate_axiom_decls", "unexpected_axiom_decls", "malformed_axiom_decls", "diagnostic_taint_lines"):
        if type(rec[fld]) is not int or rec[fld] != 0:
            return {"ok": False, "score_bps": -26000, "error": f"NONZERO_{fld.upper()}"}

    provided_mac = rec["receipt_hmac_sha256"]
    expected_mac = compute_receipt_hmac_sha256_v121(
        hmac_secret_key, EXPECTED_SCHEMA, EXPECTED_SCOPE, lver, src_sha, ax_sha, ft,
        trust_level=0, warning_as_error=True, preflight_findings_count=0,
    )
    if not (type(provided_mac) is str and _HEX64_RE.match(provided_mac) and hmac.compare_digest(provided_mac, expected_mac)):
        return {"ok": False, "score_bps": -26000, "error": "INVALID_KEYED_HMAC"}

    return {"ok": True, "score_bps": proofgate_v121_zerodunder_k3s4_gate_bps(1, 1, 100, 100, 100), "hmac_valid": True}


def audit_and_seal_lean_source_v121(
    lean_src: Any, secret_key: Any, lean_version: Any,
    axioms_sha256: Any, formal_theorems: Any,
) -> dict[str, Any]:
    """V352: Exception-free fail-closed end-to-end preflight + canonical receipt sealer."""
    findings = preflight_scan_v121_vectors(lean_src)
    if findings:
        return {
            "ok": False,
            "score_bps": proofgate_v121_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": "PREFLIGHT_REJECTED",
            "preflight_findings_count": len(findings),
            "findings": findings,
            "receipt": None,
        }
    try:
        source_bytes = lean_src.encode("utf-8")
    except UnicodeEncodeError:
        return {
            "ok": False,
            "score_bps": proofgate_v121_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": "INVALID_UTF8_SURROGATE_SOURCE",
            "preflight_findings_count": 1,
            "findings": [{"id": "V347", "code": "PREFLIGHT_INVALID_UTF8_SOURCE_V121", "snippet": "surrogate"}],
            "receipt": None,
        }
    source_sha256 = hashlib.sha256(source_bytes).hexdigest()
    try:
        receipt = build_canonical_kenv_v121_receipt(
            secret_key=secret_key,
            lean_version=lean_version,
            source_sha256=source_sha256,
            axioms_sha256=axioms_sha256,
            formal_theorems=formal_theorems,
            trust_level=0,
            warning_as_error=True,
            preflight_findings_count=0,
        )
    except ValueError as exc:
        return {
            "ok": False,
            "score_bps": proofgate_v121_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": str(exc),
            "preflight_findings_count": 0,
            "findings": [],
            "receipt": None,
        }
    ver = verify_kenv_v121_receipt(
        receipt_line=receipt,
        hmac_secret_key=secret_key,
        expected_source_sha256=source_sha256,
        expected_axioms_sha256=axioms_sha256,
        expected_lean_version=lean_version,
        min_formal_theorems=1,
    )
    return {
        "ok": ver["ok"],
        "score_bps": ver["score_bps"],
        "error": ver.get("error"),
        "preflight_findings_count": 0,
        "findings": [],
        "source_sha256": source_sha256,
        "receipt": receipt if ver["ok"] else None,
        "verification": ver,
    }


def audit_gate_ast_purity_v121() -> dict[str, int]:
    tree = ast.parse(_GATE_V121_SRC)
    counts = {"Import": 0, "Call": 0, "Attribute": 0, "Try": 0, "Loop": 0, "Match": 0, "JoinedStr": 0, "chr36": _GATE_V121_SRC.count(chr(36))}
    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            counts["Import"] += 1
        elif isinstance(node, ast.Call):
            counts["Call"] += 1
        elif isinstance(node, ast.Attribute):
            counts["Attribute"] += 1
        elif isinstance(node, ast.Try):
            counts["Try"] += 1
        elif isinstance(node, (ast.For, ast.While, ast.AsyncFor)):
            counts["Loop"] += 1
        elif isinstance(node, ast.Match):
            counts["Match"] += 1
        elif isinstance(node, ast.JoinedStr):
            counts["JoinedStr"] += 1
    return counts
