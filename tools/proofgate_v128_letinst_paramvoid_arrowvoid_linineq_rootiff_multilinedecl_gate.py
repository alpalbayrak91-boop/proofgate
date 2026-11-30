#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate v12.8 LetInst / ParamVoid / ArrowVoid / LinIneq / RootIff / MultilineDecl Zero-Dunder Gate.

Closes 6 constructive counter-model defect classes proven on Lean 4.36.0 against
tools/proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate.py:
1) V127-D1 (V389): Local `let` core typeclass instances inside theorem/def types or bodies
   (`let _ : LE Nat := ...`, `let _ : OfNat Nat 2 := ...`, `let _ : BEq Nat := ...`) and
   derived `class`/`structure ... extends LE` hijacking (`local instance : FakeLEExt Nat`,
   `attribute [local instance 10000] FakeLEExt.toLE`), preserving 0% FPR on custom classes
   and plain `let x : Nat := ...`.
2) V127-D2 (V390): Parameterized uninhabited inductives (`inductive VoidBox (a : Type) where
   | mk : False -> VoidBox a`, `VoidRecP Nat`) matched by head token, and wrapper-argument
   uninhabited inductives (`Nat x Empty`, `PProd Nat False`, `Id Empty`, `Thunk Empty`)
   via wrapper decomposition inside LFP inhabitation analysis, preserving 0% FPR on
   inhabited parameterized inductives (`InhabitedBox Nat`, `NatTree`).
3) V127-D3 (V391): Uninhabited function/arrow hypotheses (`True -> False`, `Nat -> Empty`,
   `Unit -> False`, `PUnit -> PEmpty`, `Bool -> False`), prefix logic/order relations
   (`Iff`, `LT.lt`, `LE.le`, `GT.gt`, `GE.ge`, `Nat.lt`, `Nat.le`, `Int.lt`, `Int.le`),
   and negated prefix reflexive equalities (`Not (Eq (1 : Nat) 1)`), preserving 0% FPR on
   `False -> False`, `Nat -> Nat`, `Iff True True`, `LT.lt 1 2`, `Not (Eq 1 2)`.
4) V127-D4 (V392): Linear inequality cancellation (`2 * n + 1 <= 2 * n`,
   `3 * x + 2 * y + 1 <= 3 * x + 2 * y`) and Nat weighted sub-sum contradictions
   (`n + m + 1 <= n`, `n + m + 1 = n`, `2 * n + 3 * m + 1 <= 2 * n`), preserving 0% FPR
   on satisfiable bounds (`n + m <= n`, `3 * x + 2 * y <= 3 * x + 2 * y + 1`).
5) V127-D5 (V393): Extended `_root_.` / `Init.Prelude.` / `Init.Core.` canonicalization
   covering `Iff`, `Exists`, `BitVec`, `UInt8..64`, `USize`, `Unit`, `PUnit`, `Coe`,
   `CoeTC`, `CoeHead`, `CoeTail`, `LawfulBEq`, `Option`, `List`, `Ordering`.
6) V127-D6 (V394): Multi-line active declaration header `lemma` parameter guard
   (`def d6\n    lemma x : ...`, `theorem t\n    lemma x : ...`) preventing theorem count
   inflation across indented continuation lines, preserving top-level and chained counting.
7) Preserves CPython [-5..256] immortal-singleton IS_OP zero-dunder Pure-AST
   K3 step-4 supermodular gate (0-Import/0-Call/0-Attribute/0-Try/0-Loop/0-Match/
   0-JoinedStr/0-chr36).
KURAL-3 compliant: 0 chr(36).
"""
from __future__ import annotations

import ast
from collections import deque
import hashlib
import hmac
import json
import math
import re
from typing import Any

EXPECTED_SCHEMA = "alplab.kernel_env_meta_whnf.v128"
EXPECTED_SCOPE = "KERNEL_LEVEL_AUDIT"
EXPECTED_PREFIX = "KENV_V128_JSON:"
HMAC_DOMAIN = "ALPLAB_KENV_V128_HMAC_V1"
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

EXPECTED_RECEIPT_KEYS_V128: frozenset[str] = frozenset({
    "schema", "verification_scope", "lean_version", "formal_theorems",
    "trust_level", "warning_as_error", "preflight_findings_count",
    "sorry_ax_count", "duplicate_axiom_decls", "unexpected_axiom_decls",
    "malformed_axiom_decls", "diagnostic_taint_lines",
    "source_sha256", "axioms_sha256", "receipt_hmac_sha256",
})

_UID = r"[^\W\d][\w'!?\u2080-\u2089\u2070-\u2079\u2090-\u209c]*"
_SIMPLE_ASCII_IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_']*\Z")
_ROOT_QUAL_RE = re.compile(
    r"\b(?:_root_\.|Init\.Prelude\.|Init\.Core\.)"
    r"(False|True|Empty|PEmpty|Fin|Nat|Int|Bool|Nonempty|Inhabited|Sum|PSum|Except|"
    r"Prod|PProd|PLift|ULift|Subtype|Sigma|PSigma|And|Or|Not|Iff|Exists|Eq|Ne|Id|Thunk|"
    r"Unit|PUnit|BitVec|UInt8|UInt16|UInt32|UInt64|USize|Option|List|Ordering|"
    r"sorry|sorryAx|LE|LT|GE|GT|BEq|LawfulBEq|OfNat|Coe|CoeTC|CoeHead|CoeTail|"
    r"Decidable|DecidableEq|HAdd|HSub|HMul|HDiv|HMod|HPow|Add|Sub|Mul|Div|Mod|Neg|Zero|One)\b"
)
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
    "PSum", "Prod", "PProd", "Sigma", "PSigma", "ULift", "PLift", "Subtype", "Fin",
    "Nonempty", "Inhabited", "And", "Or", "Not", "Iff", "Eq", "Ne", "Exists",
    "Ordering", "Except", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
    "Id", "Thunk", "Prop", "Type", "Sort", "Unit", "PUnit", "String", "Char",
    "where", "extends", "with", "by",
})
_INHABITED_CORE_TYPES = frozenset({
    "True", "Unit", "PUnit", "Nat", "Int", "Bool", "String", "Char",
})

_TOP_DECL_KW_SET = frozenset({
    "theorem", "lemma", "def", "abbrev", "example", "inductive", "structure", "class",
    "instance", "axiom", "opaque", "namespace", "section", "end", "mutual", "notation",
    "macro", "macro_rules", "syntax", "declare_syntax_cat", "prefix", "infix", "infixl",
    "infixr", "postfix", "variable", "include", "omit", "open", "set_option", "attribute",
    "elab", "elab_rules", "run_cmd", "initialize", "builtin_initialize",
})
_HEADER_OWNER_KW_SET = frozenset({
    "theorem", "lemma", "def", "abbrev", "example", "inductive", "structure", "class",
    "instance", "axiom", "opaque",
})
_HEADER_EXIT_KW_SET = frozenset({
    "where", "by", "end", "section", "namespace", "open", "variable",
    "include", "omit", "attribute", "set_option",
})
_LEMMA_COLON_STOP_KW_SET = _TOP_DECL_KW_SET | frozenset({
    "where", "have", "let", "show", "match", "if", "then", "else", "do",
    "by", "return", "fun", "from", "in", "with", "deriving",
})
_TOP_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|inductive|structure|class|instance|axiom|opaque|"
    r"namespace|section|end|mutual|notation|macro|macro_rules|syntax|declare_syntax_cat|"
    r"prefix|infix|infixl|infixr|postfix|variable|include|omit|open|set_option|attribute|"
    r"#print|#check|elab|elab_rules|run_cmd|initialize|builtin_initialize)\b"
)
_IND_INLINE_RE = re.compile(
    rf"\binductive\s+({_UID})\s*(.*?):\s*"
    r"((?:(?:Nat|Bool)\s*(?:\u2192|->)\s*)*)(?:Prop|Type(?:\s+\d+)?)\b([^\n]*)"
)
_IND_NOANNOT_RE = re.compile(
    rf"\binductive\s+({_UID})\s*(.*?)\bwhere\b([^\n]*)"
)
_STRUCT_OR_CLASS_HEADER_RE = re.compile(
    rf"\A(?:structure|class)\s+({_UID})\b(.*?)(?:\bwhere\b(.*))?\Z",
    re.DOTALL,
)
_CTOR_PREFIX_RE = re.compile(rf"\A{_UID}\s*::\s*")
_LET_TYPED_INST_RE = re.compile(
    r"\blet\s+[^:\n;=]{1,64}:\s*([^:=\n;]{2,120})\s*:="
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
_NAT_SUCC_ZERO_RE = re.compile(
    rf"\A(?:"
    rf"(?:({_UID})\s*\+\s*1|1\s*\+\s*({_UID})|Nat\.succ\s+({_UID}))\s*(?:=|<=|\u2264)\s*0|"
    rf"0\s*(?:=|>=|\u2265)\s*(?:({_UID})\s*\+\s*1|1\s*\+\s*({_UID})|Nat\.succ\s+({_UID}))"
    rf")\Z"
)
_VAR_PLUS_CONST_RE = re.compile(
    rf"\A(?:({_UID})\s*\+\s*(\d+)|(\d+)\s*\+\s*({_UID})|Nat\.succ\s+({_UID}))\Z"
)
_VAR_MINUS_CONST_RE = re.compile(
    rf"\A({_UID})\s*-\s*(\d+)\Z"
)
_VAR_MINUS_VAR_RE = re.compile(
    rf"\A({_UID})\s*-\s*({_UID})\Z"
)
_VAR_MOD_CONST_RE = re.compile(
    rf"\A({_UID})\s*%\s*(\d+)\Z"
)
_VAR_MUL_CONST_RE = re.compile(
    rf"\A(?:({_UID})\s*\*\s*(-?\d+)|(-?\d+)\s*\*\s*({_UID}))\Z"
)
_SELF_SUB_RE = re.compile(
    rf"\A({_UID})\s*-\s*\1\Z"
)
_SELF_ADD_RE = re.compile(
    rf"\A({_UID})\s*\+\s*\1\Z"
)
_LET_BIND_SEMI_OR_NL_RE = re.compile(
    rf"\Alet\s+({_UID})(?:\s*:\s*[^:=\n;]+)?\s*:=\s*([^;\n]+)(?:;|\n)\s*(.+)\Z",
    re.DOTALL,
)
_EXISTS_PREFIX_RE = re.compile(r"\A(?:\u2203|\bExists\b|\bexists\b)\s+[^,]+,\s*(.+)\Z", re.DOTALL)
_FUN_BINDER_RE = re.compile(
    r"\A(?:fun|\u03bb)\s+(.+?)\s*(?:=>|\u21a6)\s*(.+)\Z",
    re.DOTALL,
)
_ATTR_INST_BLOCK_RE = re.compile(r"@\[[^\]]*\binstance\b[^\]]*\]")
_STANDALONE_ATTR_INST_RE = re.compile(
    r"\Aattribute\s+\[[^\]]*\binstance\b[^\]]*\]\s+(.+)\Z",
    re.DOTALL,
)

_ESCAPE_ATTR_RE = re.compile(
    r"(?:@|\battribute\s+)\s*\[[^\]]*\b(?:implemented_by|extern|csimp)\b[^\]]*\]"
)
_UNSAFE_OPTION_RE = re.compile(
    r"\bset_option\s+(?:warningAsError\s+false|debug\.skipKernelTC\s+true|"
    r"debug\.proofAsSorry\s+true|debug\.byAsSorry\s+true)\b"
)
_UNSOUND_PRIM_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|decide\s*\+\s*native|bv_decide|"
    r"(?:Lean\.)?ofReduceBool|(?:Lean\.)?ofReduceNat|(?:Lean\.)?reduceBool|"
    r"(?:Lean\.)?reduceNat|(?:Lean\.)?trustCompiler)\b"
)
_AXIOM_OR_UNSAFE_DECL_RE = re.compile(r"\b(?:axiom|unsafe)\b")
_META_ESCAPE_CMD_RE = re.compile(
    r"\b(?:elab|elab_rules|macro|macro_rules|run_cmd|initialize|builtin_initialize)\b"
)
_SYNTAX_HIJACK_KW_SET = frozenset({
    "notation", "prefix", "infix", "infixl", "infixr", "postfix",
    "syntax", "declare_syntax_cat",
})
_CORE_HIJACK_CLASSES = frozenset({
    "LE", "LT", "GE", "GT", "BEq", "Decidable", "DecidableEq", "OfNat",
    "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow",
    "Add", "Sub", "Mul", "Div", "Mod", "Neg", "Zero", "One",
    "Inhabited", "Nonempty", "LawfulBEq", "Coe", "CoeTC", "CoeHead", "CoeTail",
})
_CORE_HIJACK_TYPES = frozenset({
    "Nat", "Int", "Bool", "String", "Char", "Fin", "BitVec",
    "UInt8", "UInt16", "UInt32", "UInt64", "USize",
    "Prop", "Empty", "PEmpty", "False",
})
_TWO_CHAR_OPS = frozenset({
    "=>", ":=", "<|", "|>", "->", "<-", "&&", "||", "==", "!=", "<=", ">=", "::", "++",
})
_NON_DECL_LEMMA_PREV_TOKS = frozenset({
    "let", "fun", "have", "show", "return", "then", "else", "if", "do",
    "by", "exact", "apply", "refine", "match", "with", "in", "from",
    "+", "-", "*", "/", "=", ":=", "=>", "->", "<-", "<|", "|>",
    ";", ",", "|", "&&", "||", "==", "!=", "<=", ">=", "::", "++",
    "\u21a6", "\u2192", "\u2190", "\u21d2", "\u2264", "\u2265", "\u2260",
    "\u2227", "\u2228", "\u00ac", "\u00d7", "\u2218", ")", "}",
})


def _build_zerodunder_gate_v128():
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
        "def proofgate_v128_zerodunder_k3s4_gate_bps(policy_ok: int, ood_ok: int, u1: int, u2: int, u3: int) -> int:\n"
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
    return ns["proofgate_v128_zerodunder_k3s4_gate_bps"], src


proofgate_v128_zerodunder_k3s4_gate_bps, _GATE_V128_SRC = _build_zerodunder_gate_v128()


def _match_interp_prefix_v128(src: str, pos: int) -> int | None:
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


def _match_char_literal_len_v128(src: str, pos: int) -> tuple[int, int] | None:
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


def _tag_str_literal_v128(raw_content: str) -> str:
    digest = hashlib.sha256(raw_content.encode("utf-8", errors="surrogatepass")).hexdigest()[:16]
    return f"__PG_STR_{digest}__"


def _scan_raw_str_v128(src: str, pos: int) -> tuple[int, str] | None:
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


def _strip_comments_and_redact_lits_v128(src: str) -> str:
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
                    rs = _scan_raw_str_v128(src, pos)
                    if rs is not None:
                        pos = rs[0]
                        continue
                    cl = _match_char_literal_len_v128(src, pos)
                    if cl is not None:
                        pos += cl[0]
                        continue
                    qpos = _match_interp_prefix_v128(src, pos)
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
                out.append("\u00ab_id_\u00bb")
                break
            inner_g = src[i + 1 : end_g]
            if "/-" in inner_g or "--" in inner_g or '"' in inner_g:
                out.append("\u00ab_sanitized_id_\u00bb")
            elif _SIMPLE_ASCII_IDENT_RE.match(inner_g):
                out.append(inner_g)
            else:
                out.append(src[i : end_g + 1])
            i = end_g + 1
            continue

        qpos = _match_interp_prefix_v128(src, i)
        if qpos is not None:
            start_i = i
            end_i = _scan_interp_str(qpos)
            out.append(_tag_str_literal_v128(src[start_i:end_i]))
            i = end_i
            continue

        rs = _scan_raw_str_v128(src, i)
        if rs is not None:
            end_pos, raw_inner = rs
            out.append(_tag_str_literal_v128(raw_inner))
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
            out.append(_tag_str_literal_v128("".join(buf)))
            continue

        cl = _match_char_literal_len_v128(src, i)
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
    cleaned = "".join(out)
    for _ in range(3):
        nxt_c = _ROOT_QUAL_RE.sub(r"\1", cleaned)
        if nxt_c == cleaned:
            break
        cleaned = nxt_c
    return cleaned


def _strip_outer_parens_v128(s: str) -> str:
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


def _strip_outer_delims_v128(s: str) -> str:
    cur = s.strip()
    pairs = {"(": ")", "{": "}", "[": "]"}
    while len(cur) >= 2 and cur[0] in pairs and cur[-1] == pairs[cur[0]]:
        open_ch = cur[0]
        close_ch = pairs[open_ch]
        depth = 0
        balanced_outer = True
        for idx, ch in enumerate(cur):
            if ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0 and idx < len(cur) - 1:
                    balanced_outer = False
                    break
        if balanced_outer and depth == 0:
            cur = cur[1:-1].strip()
        else:
            break
    return cur


def _split_top_level_op_v128(expr: str, ops: tuple[str, ...]) -> list[str]:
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


def _prev_non_ws_token_v128(cleaned: str, pos: int) -> str:
    j = pos - 1
    while j >= 0 and cleaned[j] in " \t\r\n":
        j -= 1
    if j < 0:
        return ""
    if cleaned[j].isalnum() or cleaned[j] in "_'":
        k = j
        while k >= 0 and (cleaned[k].isalnum() or cleaned[k] in "_'"):
            k -= 1
        return cleaned[k + 1 : j + 1]
    if j >= 1 and cleaned[j - 1 : j + 1] in _TWO_CHAR_OPS:
        return cleaned[j - 1 : j + 1]
    return cleaned[j]


def _next_non_ws_slice_v128(cleaned: str, end_pos: int) -> str:
    n = len(cleaned)
    j = end_pos
    while j < n and cleaned[j] in " \t\r\n":
        j += 1
    return cleaned[j : min(n, j + 48)]


def _is_inside_active_decl_header_v128(cleaned: str, pos: int) -> bool:
    """V394: Tracks active declaration header across same-line AND indented multi-line headers."""
    line_start = cleaned.rfind("\n", 0, pos) + 1
    cur_line_prefix = cleaned[line_start:pos]
    is_indented_cont = bool(cur_line_prefix) and all(c in " \t" for c in cur_line_prefix)

    win_start = max(0, pos - 2048)
    if win_start > 0:
        nl = cleaned.find("\n", win_start, pos)
        if nl != -1:
            win_start = nl + 1

    seg = cleaned[win_start:pos]
    depth = 0
    in_header = False
    crossed_newline_since_owner = False
    n = len(seg)
    i = 0
    while i < n:
        ch = seg[i]
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == "\n":
                if in_header:
                    crossed_newline_since_owner = True
                i += 1
                continue
            if ch == ";":
                in_header = False
                crossed_newline_since_owner = False
                i += 1
                continue
            if ch == ":" and i + 1 < n and seg[i + 1] == "=":
                in_header = False
                crossed_newline_since_owner = False
                i += 2
                continue
            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < n and (seg[j].isalnum() or seg[j] in "_'"):
                    j += 1
                tok = seg[i:j]
                prev_ch = seg[i - 1] if i > 0 else " "
                if prev_ch != ".":
                    if tok in _HEADER_OWNER_KW_SET:
                        in_header = True
                        crossed_newline_since_owner = False
                    elif tok in _HEADER_EXIT_KW_SET:
                        in_header = False
                        crossed_newline_since_owner = False
                i = j
                continue
        i += 1

    if not in_header:
        return False
    if crossed_newline_since_owner and not is_indented_cont and not cur_line_prefix.strip():
        return False
    return True


def _has_decl_type_colon_before_assign_v128(cleaned: str, start_pos: int) -> bool:
    n = len(cleaned)
    depth = 0
    i = start_pos
    limit = min(n, start_pos + 512)
    while i < limit:
        ch = cleaned[i]
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == ";":
                return False
            if ch == ":":
                nxt = cleaned[i + 1] if i + 1 < n else ""
                if nxt == "=":
                    return False
                if nxt == ":":
                    i += 2
                    continue
                return True
            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < limit and (cleaned[j].isalnum() or cleaned[j] in "_'"):
                    j += 1
                kw = cleaned[i:j]
                if kw in _LEMMA_COLON_STOP_KW_SET:
                    return False
                i = j
                continue
        i += 1
    return False


def _is_valid_decl_keyword_v128(cleaned: str, pos: int, end_pos: int, tok: str) -> bool:
    if tok == "lemma":
        if _is_inside_active_decl_header_v128(cleaned, pos):
            return False
        prev_tok = _prev_non_ws_token_v128(cleaned, pos)
        if prev_tok in _NON_DECL_LEMMA_PREV_TOKS:
            return False
        nxt = _next_non_ws_slice_v128(cleaned, end_pos)
        if not nxt or not re.match(rf"\A{_UID}\b", nxt):
            return False
        if re.match(r"\A(?:in|where|:=|=|\+|-|\*|/|;|then|else)\b", nxt):
            return False
        if not _has_decl_type_colon_before_assign_v128(cleaned, end_pos):
            return False
    return True


def _find_top_level_keyword_positions_v128(
    cleaned: str, keywords: frozenset[str]
) -> list[tuple[int, str]]:
    hits: list[tuple[int, str]] = []
    depth = 0
    n = len(cleaned)
    i = 0
    while i < n:
        ch = cleaned[i]
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and (ch.isalpha() or ch == "_"):
            j = i + 1
            while j < n and (cleaned[j].isalnum() or cleaned[j] in "_'"):
                j += 1
            tok = cleaned[i:j]
            prev_ch = cleaned[i - 1] if i > 0 else " "
            if tok in keywords and prev_ch != "." and _is_valid_decl_keyword_v128(cleaned, i, j, tok):
                hits.append((i, tok))
            i = j
            continue
        i += 1
    return hits


def _find_top_level_assign_v128(chunk: str) -> int:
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


def _find_top_level_colon_v128(seg: str) -> int:
    depth = 0
    n = len(seg)
    i = 0
    while i < n:
        ch = seg[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if i + 1 < n and seg[i + 1] in ("=", ":"):
                i += 2
                continue
            return i
        i += 1
    return -1


def _find_header_end_v128(chunk: str) -> int:
    assign_pos = _find_top_level_assign_v128(chunk)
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


def _unwrap_let_bindings_v128(expr: str) -> str:
    cur = _strip_outer_parens_v128(expr)
    for _ in range(8):
        ml = _LET_BIND_SEMI_OR_NL_RE.match(cur)
        if not ml:
            break
        var_name = ml.group(1).strip()
        rhs = _strip_outer_parens_v128(ml.group(2).strip())
        body = ml.group(3).strip()
        cur = re.sub(rf"(?<!\w){re.escape(var_name)}(?!\w)", f"({rhs})", body)
        cur = _strip_outer_parens_v128(cur)
    return cur


def _split_forall_prefix_v128(expr: str) -> tuple[str, str] | None:
    s = _strip_outer_parens_v128(expr)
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


def _record_binder_type_v128(
    names_part: str,
    ty_s: str,
    fin_bounds: dict[str, int],
    nat_vars: set[str],
    int_vars: set[str] | None = None,
    var_types: dict[str, str] | None = None,
    binder_names: set[str] | None = None,
) -> None:
    ty_clean = _strip_outer_parens_v128(ty_s)
    for nm in names_part.split():
        if nm and nm != "_":
            if var_types is not None:
                var_types[nm] = ty_s
            if binder_names is not None:
                binder_names.add(nm)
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
    elif ty_clean == "Int" and int_vars is not None:
        for nm in names_part.split():
            if nm and nm != "_":
                int_vars.add(nm)


def _extract_binders_from_segment_v128(
    seg: str,
    hyps: list[str],
    fin_bounds: dict[str, int],
    nat_vars: set[str],
    int_vars: set[str] | None = None,
    var_types: dict[str, str] | None = None,
    binder_names: set[str] | None = None,
) -> None:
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
            colon_i = _find_top_level_colon_v128(inner)
            if colon_i != -1:
                names_part = inner[:colon_i]
                ty = inner[colon_i + 1 :]
                ap = _find_top_level_assign_v128(ty)
                if ap != -1:
                    ty = ty[:ap]
                ty_s = ty.strip()
                hyps.append(ty_s)
                _record_binder_type_v128(
                    names_part, ty_s, fin_bounds, nat_vars, int_vars, var_types, binder_names
                )
            elif open_ch == "[" and inner:
                hyps.append(inner)
            i = j
            continue
        i += 1
    if not found_grouped:
        colon_i = _find_top_level_colon_v128(s)
        if colon_i != -1:
            names_part = s[:colon_i]
            ty_s = s[colon_i + 1 :].strip()
            hyps.append(ty_s)
            _record_binder_type_v128(
                names_part, ty_s, fin_bounds, nat_vars, int_vars, var_types, binder_names
            )


def _extract_param_names_from_segment_v128(params_seg: str) -> list[str]:
    names: list[str] = []
    s = params_seg.strip()
    if not s:
        return names
    n = len(s)
    i = 0
    while i < n:
        ch = s[i]
        if ch in "({[":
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
            names_part = inner.split(":", 1)[0] if ":" in inner else inner
            for nm in names_part.split():
                if nm and nm != "_":
                    names.append(nm)
            i = j
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (s[j].isalnum() or s[j] in "_'"):
                j += 1
            nm = s[i:j]
            if nm and nm != "_":
                names.append(nm)
            i = j
            continue
        i += 1
    return names


def _extract_prop_aliases_v128(cleaned: str) -> dict[str, tuple[list[str], str]]:
    aliases: dict[str, tuple[list[str], str]] = {}
    all_hits = _find_top_level_keyword_positions_v128(cleaned, _TOP_DECL_KW_SET)
    for idx, (pos, kw) in enumerate(all_hits):
        if kw not in ("abbrev", "def"):
            continue
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(cleaned)
        chunk = cleaned[pos:end].strip()
        assign_pos = _find_top_level_assign_v128(chunk)
        if assign_pos == -1:
            continue
        lhs = chunk[:assign_pos].strip()
        rhs_raw = chunk[assign_pos + 2 :].strip()
        if not rhs_raw:
            continue
        m_head = re.match(rf"\A(?:abbrev|def)\s+({_UID})(.*)\Z", lhs, re.DOTALL)
        if not m_head:
            continue
        nm = m_head.group(1).strip()
        rest_lhs = m_head.group(2).strip()
        if nm in _RESERVED_NAMES:
            continue
        colon_pos = _find_top_level_colon_v128(rest_lhs)
        if colon_pos != -1:
            params_raw = rest_lhs[:colon_pos].strip()
            ret_ty = rest_lhs[colon_pos + 1 :].strip()
            ret_tail = _split_top_level_op_v128(ret_ty, ("\u2192", "->"))[-1].strip()
            if not re.fullmatch(r"(?:Prop|Type(?:\s+\w+)?|Sort(?:\s+\w+)?)", ret_tail):
                continue
        else:
            params_raw = rest_lhs
        param_names = _extract_param_names_from_segment_v128(params_raw)
        aliases[nm] = (param_names, _strip_outer_parens_v128(rhs_raw))
    return aliases


def _split_app_args_v128(expr: str) -> list[str]:
    toks: list[str] = []
    n = len(expr)
    i = 0
    while i < n:
        while i < n and expr[i] in " \t\r\n":
            i += 1
        if i >= n:
            break
        if expr[i] in "({[":
            open_ch = expr[i]
            close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if expr[j] == open_ch:
                    d += 1
                elif expr[j] == close_ch:
                    d -= 1
                j += 1
            toks.append(expr[i:j].strip())
            i = j
        else:
            j = i
            while j < n and expr[j] not in " \t\r\n({[":
                j += 1
            toks.append(expr[i:j].strip())
            i = j
    return toks


def _unfold_prop_alias_v128(atom: str, aliases: dict[str, tuple[list[str], str]]) -> str:
    cur = _strip_outer_parens_v128(atom)
    seen: set[str] = set()
    for _ in range(8):
        if cur in aliases and cur not in seen:
            params, rhs = aliases[cur]
            if not params:
                seen.add(cur)
                cur = _strip_outer_parens_v128(rhs)
                continue
        toks = _split_app_args_v128(cur)
        if len(toks) >= 2 and toks[0] in aliases and toks[0] not in seen:
            head = toks[0]
            params, rhs = aliases[head]
            args = toks[1:]
            if not params:
                seen.add(head)
                cur = _strip_outer_parens_v128(f"({rhs}) " + " ".join(args))
                continue
            if params and len(args) == len(params):
                seen.add(head)
                body = rhs
                for p_nm, a_val in zip(params, args):
                    body = re.sub(rf"(?<!\w){re.escape(p_nm)}(?!\w)", _strip_outer_parens_v128(a_val), body)
                cur = _strip_outer_parens_v128(body)
                continue
        break
    return cur


def _unfold_tokens_in_type_v128(ty: str, aliases: dict[str, tuple[list[str], str]]) -> str:
    cur = _unfold_prop_alias_v128(ty, aliases)
    for _ in range(6):
        changed = False
        for nm, (params, rhs) in aliases.items():
            if not params and re.search(rf"(?<!\w){re.escape(nm)}(?!\w)", cur):
                nxt = re.sub(rf"(?<!\w){re.escape(nm)}(?!\w)", f"({rhs})", cur)
                if nxt != cur:
                    cur = nxt
                    changed = True
        if not changed:
            break
    return cur


def _decompose_wrapper_hyps_v128(
    hyps: list[str],
    fin_bounds: dict[str, int],
    nat_vars: set[str],
    int_vars: set[str],
    aliases: dict[str, tuple[list[str], str]],
) -> list[str]:
    out: list[str] = []
    queue: deque[tuple[str, int]] = deque((h, 0) for h in hyps)
    while queue:
        raw_h, depth = queue.popleft()
        cur = _unfold_prop_alias_v128(_strip_outer_parens_v128(raw_h), aliases)
        if not cur:
            continue
        if len(_split_top_level_op_v128(cur, ("\u2192", "->"))) >= 2:
            out.append(cur)
            continue
        if depth >= 6:
            out.append(cur)
            continue

        if cur.startswith("{") and cur.endswith("}"):
            inner = cur[1:-1].strip()
            sub_parts = _split_top_level_op_v128(inner, ("//",))
            if len(sub_parts) == 2:
                binder_seg, pred_seg = sub_parts[0].strip(), sub_parts[1].strip()
                b_colon = _find_top_level_colon_v128(binder_seg)
                if b_colon != -1:
                    b_names = binder_seg[:b_colon].strip()
                    b_ty = binder_seg[b_colon + 1 :].strip()
                    _record_binder_type_v128(b_names, b_ty, fin_bounds, nat_vars, int_vars)
                    queue.append((b_ty, depth + 1))
                if pred_seg:
                    queue.append((pred_seg, depth + 1))
                continue

        prod_parts = _split_top_level_op_v128(cur, ("\u00d7",))
        if len(prod_parts) >= 2:
            for pp in prod_parts:
                p_clean = _strip_outer_parens_v128(pp)
                b_colon = _find_top_level_colon_v128(p_clean)
                if b_colon != -1:
                    b_names = p_clean[:b_colon].strip()
                    b_ty = p_clean[b_colon + 1 :].strip()
                    _record_binder_type_v128(b_names, b_ty, fin_bounds, nat_vars, int_vars)
                    queue.append((b_ty, depth + 1))
                else:
                    queue.append((p_clean, depth + 1))
            continue

        toks = _split_app_args_v128(cur)
        if len(toks) == 3 and toks[0] in ("Prod", "PProd", "And"):
            queue.append((toks[1], depth + 1))
            queue.append((toks[2], depth + 1))
            continue

        if len(toks) == 2 and toks[0] in ("PLift", "ULift", "Nonempty", "Inhabited", "Id", "Thunk"):
            queue.append((toks[1], depth + 1))
            continue

        if len(toks) >= 2 and toks[0] in ("Subtype", "Sigma", "PSigma"):
            fn_arg = _strip_outer_parens_v128(" ".join(toks[1:]))
            mfun = _FUN_BINDER_RE.match(fn_arg)
            if mfun:
                b_seg = _strip_outer_parens_v128(mfun.group(1).strip())
                body_seg = mfun.group(2).strip()
                b_colon = _find_top_level_colon_v128(b_seg)
                if b_colon != -1:
                    b_names = b_seg[:b_colon].strip()
                    b_ty = b_seg[b_colon + 1 :].strip()
                    _record_binder_type_v128(b_names, b_ty, fin_bounds, nat_vars, int_vars)
                    queue.append((b_ty, depth + 1))
                if body_seg:
                    queue.append((body_seg, depth + 1))
                continue

        if cur.startswith("\u03a3"):
            comma_parts = _split_top_level_op_v128(cur[1:].strip(), (",",))
            if len(comma_parts) >= 2:
                b_seg = _strip_outer_parens_v128(comma_parts[0].strip())
                body_seg = ", ".join(comma_parts[1:]).strip()
                b_colon = _find_top_level_colon_v128(b_seg)
                if b_colon != -1:
                    b_names = b_seg[:b_colon].strip()
                    b_ty = b_seg[b_colon + 1 :].strip()
                    _record_binder_type_v128(b_names, b_ty, fin_bounds, nat_vars, int_vars)
                    queue.append((b_ty, depth + 1))
                if body_seg:
                    queue.append((body_seg, depth + 1))
                continue

        out.append(cur)
    return out


def _collect_scoped_vars_v128(
    cleaned: str,
    stop_pos: int,
    thm_chunk: str,
    thm_binder_names: set[str],
) -> tuple[list[str], dict[str, int], set[str], set[str]]:
    prefix = cleaned[:stop_pos]
    all_hits = _find_top_level_keyword_positions_v128(prefix, _TOP_DECL_KW_SET)
    scope_stack: list[tuple[dict[str, str], set[str], set[str]]] = [({}, set(), set())]
    for idx, (pos, kw) in enumerate(all_hits):
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(prefix)
        cmd = prefix[pos:end].strip()
        if kw in ("section", "namespace"):
            prev_vars, prev_inc, prev_omit = scope_stack[-1]
            scope_stack.append((dict(prev_vars), set(prev_inc), set(prev_omit)))
        elif kw == "end":
            if len(scope_stack) > 1:
                scope_stack.pop()
        elif kw == "variable":
            seg = cmd[len("variable") :].strip()
            vmap: dict[str, str] = {}
            _extract_binders_from_segment_v128(seg, [], {}, set(), var_types=vmap)
            scope_stack[-1][0].update(vmap)
            for nm in vmap:
                scope_stack[-1][2].discard(nm)
        elif kw == "include":
            names = cmd[len("include") :].strip().split()
            for nm in names:
                if nm in scope_stack[-1][0]:
                    scope_stack[-1][1].add(nm)
                    scope_stack[-1][2].discard(nm)
        elif kw == "omit":
            names = cmd[len("omit") :].strip().split()
            for nm in names:
                scope_stack[-1][1].discard(nm)
                scope_stack[-1][2].add(nm)

    cur_vars, cur_inc, cur_omit = scope_stack[-1]
    inc_hyps: list[str] = []
    fin_bounds: dict[str, int] = {}
    nat_vars: set[str] = set()
    int_vars: set[str] = set()
    for nm in sorted(cur_vars):
        explicitly_included = nm in cur_inc
        auto_referenced = (
            nm not in cur_omit
            and nm not in thm_binder_names
            and bool(re.search(rf"(?<!\w){re.escape(nm)}(?!\w)", thm_chunk))
        )
        if not (explicitly_included or auto_referenced):
            continue
        ty_s = cur_vars[nm]
        inc_hyps.append(ty_s)
        _record_binder_type_v128(nm, ty_s, fin_bounds, nat_vars, int_vars)
    return inc_hyps, fin_bounds, nat_vars, int_vars


def _extract_derived_core_classes_v128(
    cleaned: str,
    aliases: dict[str, tuple[list[str], str]],
) -> set[str]:
    """V389: Finds classes/structures that transitively extend a core hijack typeclass."""
    all_hits = _find_top_level_keyword_positions_v128(cleaned, _TOP_DECL_KW_SET)
    bases_map: dict[str, list[str]] = {}
    for idx, (pos, kw) in enumerate(all_hits):
        if kw not in ("class", "structure"):
            continue
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(cleaned)
        chunk = cleaned[pos:end].strip()
        ms = _STRUCT_OR_CLASS_HEADER_RE.match(chunk)
        if not ms:
            continue
        cname = ms.group(1).strip()
        hdr_mid = ms.group(2) or ""
        mext = re.search(r"\bextends\b(.+)", hdr_mid, re.DOTALL)
        if not mext:
            continue
        ext_seg = re.split(r"\b(?:deriving|where)\b", mext.group(1))[0].strip()
        bases: list[str] = []
        for part in _split_top_level_op_v128(ext_seg, (",",)):
            unfolded = _unfold_tokens_in_type_v128(part.strip(), aliases)
            ptoks = _split_app_args_v128(unfolded)
            if ptoks:
                bases.append(ptoks[0])
        if bases:
            bases_map[cname] = bases

    derived: set[str] = set()
    for _ in range(8):
        changed = False
        eff = _CORE_HIJACK_CLASSES | derived
        for cname, bases in bases_map.items():
            if cname in derived:
                continue
            if any(b in eff for b in bases):
                derived.add(cname)
                changed = True
        if not changed:
            break
    return derived


def _target_has_core_hijack_pair_v128(
    target_ty: str,
    aliases: dict[str, tuple[list[str], str]] | None = None,
    extra_classes: set[str] | None = None,
) -> bool:
    unfolded = _unfold_tokens_in_type_v128(target_ty, aliases or {})
    toks = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", unfolded))
    cls_set = _CORE_HIJACK_CLASSES | (extra_classes or set())
    return bool((toks & cls_set) and (toks & _CORE_HIJACK_TYPES))


def _check_core_instance_hijack_v128(
    cleaned: str,
    prop_aliases: dict[str, tuple[list[str], str]],
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    derived_classes = _extract_derived_core_classes_v128(cleaned, prop_aliases)
    all_hits = _find_top_level_keyword_positions_v128(cleaned, _TOP_DECL_KW_SET)
    core_def_sigs: dict[str, str] = {}
    def_entries: list[tuple[str, str, str, bool]] = []

    for mlet in _LET_TYPED_INST_RE.finditer(cleaned):
        ty_s = mlet.group(1).strip()
        if _target_has_core_hijack_pair_v128(ty_s, prop_aliases, derived_classes):
            findings.append({
                "id": "V389",
                "code": "PREFLIGHT_LET_CORE_INSTANCE_HIJACK_V128",
                "snippet": mlet.group(0).replace("\n", " ")[:80],
            })

    for idx, (pos, kw) in enumerate(all_hits):
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(cleaned)
        chunk = cleaned[pos:end].strip()
        if kw in ("def", "abbrev"):
            where_m = re.search(r"\bwhere\b", chunk)
            assign_p = _find_top_level_assign_v128(chunk)
            cut = len(chunk)
            if where_m:
                cut = min(cut, where_m.start())
            if assign_p != -1:
                cut = min(cut, assign_p)
            hdr = chunk[:cut].strip()
            rhs = chunk[assign_p + 2 :].strip() if assign_p != -1 else ""
            colon_pos = _find_top_level_colon_v128(hdr)
            is_core_target = False
            if colon_pos != -1:
                target_ty = hdr[colon_pos + 1 :].strip()
                is_core_target = _target_has_core_hijack_pair_v128(target_ty, prop_aliases, derived_classes)
            elif rhs:
                is_core_target = _target_has_core_hijack_pair_v128(rhs, prop_aliases, derived_classes)
            m_nm = re.match(rf"\A(?:def|abbrev)\s+({_UID})\b", hdr)
            prev_end = all_hits[idx - 1][0] if idx > 0 else 0
            lead_slice = cleaned[prev_end:pos]
            has_inline_inst_attr = bool(_ATTR_INST_BLOCK_RE.search(lead_slice))
            if m_nm:
                dname = m_nm.group(1)
                if is_core_target:
                    core_def_sigs[dname] = hdr
                def_entries.append((dname, hdr, rhs, has_inline_inst_attr))

    for _ in range(8):
        changed = False
        for dname, hdr, rhs, _has_attr in def_entries:
            if dname in core_def_sigs:
                continue
            if rhs:
                rhs_toks = set(re.findall(rf"\b{_UID}\b", rhs))
                if rhs_toks & set(core_def_sigs):
                    core_def_sigs[dname] = hdr
                    changed = True
        if not changed:
            break

    for dname, hdr, _rhs, has_inline_inst_attr in def_entries:
        if has_inline_inst_attr and dname in core_def_sigs:
            findings.append({
                "id": "V383",
                "code": "PREFLIGHT_ATTR_CORE_INSTANCE_HIJACK_V128",
                "snippet": hdr.replace("\n", " ")[:80],
            })

    for idx, (pos, kw) in enumerate(all_hits):
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(cleaned)
        chunk = cleaned[pos:end].strip()

        if kw == "instance":
            where_m = re.search(r"\bwhere\b", chunk)
            assign_p = _find_top_level_assign_v128(chunk)
            cut = len(chunk)
            if where_m:
                cut = min(cut, where_m.start())
            if assign_p != -1:
                cut = min(cut, assign_p)
            hdr = chunk[:cut]
            colon_pos = _find_top_level_colon_v128(hdr)
            if colon_pos != -1:
                target_ty = hdr[colon_pos + 1 :].strip()
                if _target_has_core_hijack_pair_v128(target_ty, prop_aliases, derived_classes):
                    findings.append({
                        "id": "V389" if (set(re.findall(rf"\b{_UID}\b", target_ty)) & derived_classes) else "V383",
                        "code": "PREFLIGHT_CORE_INSTANCE_HIJACK_V128",
                        "snippet": hdr.replace("\n", " ")[:80],
                    })
            elif assign_p != -1:
                rhs = chunk[assign_p + 2 :].strip()
                rhs_toks = set(re.findall(rf"\b{_UID}\b", rhs))
                if _target_has_core_hijack_pair_v128(rhs, prop_aliases, derived_classes) or (rhs_toks & set(core_def_sigs)):
                    findings.append({
                        "id": "V383",
                        "code": "PREFLIGHT_CORE_INSTANCE_HIJACK_V128",
                        "snippet": chunk[:80].replace("\n", " "),
                    })
            continue

        if kw == "attribute":
            m_attr = _STANDALONE_ATTR_INST_RE.match(chunk)
            if m_attr:
                targets = re.findall(rf"\b{_UID}\b", m_attr.group(1))
                for tname in targets:
                    if tname in core_def_sigs:
                        findings.append({
                            "id": "V383",
                            "code": "PREFLIGHT_ATTR_CORE_INSTANCE_HIJACK_V128",
                            "snippet": f"{chunk[:40]} -> {core_def_sigs[tname][:35]}".replace("\n", " "),
                        })
                    elif tname in derived_classes:
                        findings.append({
                            "id": "V389",
                            "code": "PREFLIGHT_CLASSEXT_ATTR_CORE_HIJACK_V128",
                            "snippet": chunk[:80].replace("\n", " "),
                        })
    return findings


def _parse_typed_literal_v128(expr: str) -> tuple[str, int] | None:
    raw = expr.strip()
    s = _strip_outer_parens_v128(raw)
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


def _parse_var_plus_const_v128(expr: str) -> tuple[str, int] | None:
    s = _strip_outer_parens_v128(expr)
    m = _VAR_PLUS_CONST_RE.match(s)
    if not m:
        return None
    if m.group(1) is not None and m.group(2) is not None:
        return (m.group(1), int(m.group(2)))
    if m.group(3) is not None and m.group(4) is not None:
        return (m.group(4), int(m.group(3)))
    if m.group(5) is not None:
        return (m.group(5), 1)
    return None


def _parse_affine_var_const_v128(expr: str, disc_int_vars: set[str]) -> tuple[str, int] | None:
    s = _strip_outer_parens_v128(expr)
    if _SIGNED_INT_RE.match(s):
        return ("__ZERO__", int(s))
    if s in disc_int_vars:
        return (s, 0)
    vp = _parse_var_plus_const_v128(s)
    if vp is not None and vp[0] in disc_int_vars:
        return vp
    mm = _VAR_MINUS_CONST_RE.match(s)
    if mm and mm.group(1) in disc_int_vars:
        return (mm.group(1), -int(mm.group(2)))
    return None


def _parse_var_diff_v128(expr: str, disc_int_vars: set[str]) -> tuple[str, str] | None:
    s = _strip_outer_parens_v128(expr)
    m = _VAR_MINUS_VAR_RE.match(s)
    if m and m.group(1) in disc_int_vars and m.group(2) in disc_int_vars:
        return (m.group(1), m.group(2))
    return None


def _parse_var_mul_const_v128(expr: str) -> tuple[str, int] | None:
    s = _strip_outer_parens_v128(expr)
    m = _VAR_MUL_CONST_RE.match(s)
    if not m:
        return None
    if m.group(1) is not None and m.group(2) is not None:
        return (m.group(1), int(m.group(2)))
    if m.group(3) is not None and m.group(4) is not None:
        return (m.group(4), int(m.group(3)))
    return None


def _parse_linear_expr_v128(expr: str, disc_int_vars: set[str]) -> tuple[dict[str, int], int] | None:
    s = _strip_outer_parens_v128(expr)
    if not s:
        return None
    terms: list[tuple[int, str]] = []
    depth = 0
    sign = 1
    buf: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in "({[":
            depth += 1
            buf.append(ch)
        elif ch in ")}]":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif depth == 0 and ch in "+-":
            tok = "".join(buf).strip()
            if tok:
                terms.append((sign, tok))
                buf = []
                sign = 1 if ch == "+" else -1
            else:
                if ch == "-":
                    sign = -sign
        else:
            buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        terms.append((sign, tail))
    if not terms:
        return None
    coeffs: dict[str, int] = {}
    const = 0
    for sgn, t in terms:
        tc = _strip_outer_parens_v128(t)
        if _SIGNED_INT_RE.match(tc):
            const += sgn * int(tc)
        elif tc in disc_int_vars:
            coeffs[tc] = coeffs.get(tc, 0) + sgn
        else:
            mv = _parse_var_mul_const_v128(tc)
            if mv is not None and mv[0] in disc_int_vars:
                coeffs[mv[0]] = coeffs.get(mv[0], 0) + sgn * mv[1]
            else:
                return None
    return coeffs, const


def _parse_nat_sum_const_lower_bound_v128(expr: str, nat_set: set[str]) -> int | None:
    terms = _split_top_level_op_v128(_strip_outer_parens_v128(expr), ("+",))
    if len(terms) < 2:
        return None
    const_sum = 0
    var_count = 0
    for t in terms:
        tc = _strip_outer_parens_v128(t)
        if re.fullmatch(r"\d+", tc):
            const_sum += int(tc)
        elif tc in nat_set:
            var_count += 1
        else:
            return None
    if var_count >= 1 and const_sum >= 1:
        return const_sum
    return None


def _is_nat_sum_containing_v128(expr: str, target_var: str, nat_set: set[str]) -> bool:
    if target_var not in nat_set:
        return False
    terms = _split_top_level_op_v128(_strip_outer_parens_v128(expr), ("+",))
    if len(terms) < 2:
        return False
    found_target = False
    for t in terms:
        tc = _strip_outer_parens_v128(t)
        if tc == target_var:
            found_target = True
        elif tc in nat_set or re.fullmatch(r"\d+", tc):
            continue
        else:
            return False
    return found_target


def _strip_type_ascription_v128(expr: str) -> str:
    cur = expr.strip()
    if cur.startswith("(") and cur.endswith(")"):
        inner = _strip_outer_parens_v128(cur)
        parts = _split_top_level_op_v128(inner, (":",))
        if len(parts) == 2 and not parts[0].endswith(":"):
            return _strip_outer_parens_v128(parts[0])
    return _strip_outer_parens_v128(cur)


def _constructor_tag_v128(expr: str) -> tuple[str, str] | None:
    core = _strip_type_ascription_v128(expr)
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


def _norm_atom_ws_v128(s: str) -> str:
    return re.sub(r"\s+", " ", _strip_outer_parens_v128(s)).strip()


def _extract_param_types_v128(params_str: str) -> list[str]:
    param_types: list[str] = []
    for m in re.finditer(r"[({]\s*([^:(){}]+?)\s*:\s*(Nat|Bool)\s*[)}]", params_str):
        names = [nm for nm in m.group(1).split() if nm]
        ty = m.group(2)
        for _ in names:
            param_types.append(ty)
    return param_types


def _extract_ctor_arg_types_v128(ctor_decl: str) -> list[str]:
    arg_types: list[str] = []
    s = ctor_decl.strip()
    colon_pos = _find_top_level_colon_v128(s)
    if colon_pos != -1:
        lhs = s[:colon_pos].strip()
        rhs = s[colon_pos + 1 :].strip()
        m_head = re.match(rf"\A{_UID}\b(.*)\Z", lhs, re.DOTALL)
        if m_head and m_head.group(1).strip():
            _extract_binders_from_segment_v128(m_head.group(1).strip(), arg_types, {}, set())
        arrow_parts = _split_top_level_op_v128(rhs, ("\u2192", "->"))
        if len(arrow_parts) >= 2:
            for ap in arrow_parts[:-1]:
                arg_types.append(ap.strip())
    else:
        m_head = re.match(rf"\A{_UID}\b(.*)\Z", s, re.DOTALL)
        if m_head and m_head.group(1).strip():
            _extract_binders_from_segment_v128(m_head.group(1).strip(), arg_types, {}, set())
    return arg_types


def _extract_inductive_specs_v128(
    cleaned: str,
    prop_aliases: dict[str, tuple[list[str], str]] | None = None,
) -> dict[str, dict[str, Any]]:
    alias_map = prop_aliases or {}
    lines = cleaned.splitlines()
    specs: dict[str, dict[str, Any]] = {}
    arity0_ctors: dict[str, list[list[str]]] = {}
    i = 0
    n = len(lines)
    while i < n:
        mi = _IND_INLINE_RE.search(lines[i])
        mno = None if mi else _IND_NOANNOT_RE.search(lines[i])
        if mi or mno:
            if mi:
                name = mi.group(1)
                params_str = mi.group(2).strip()
                idx_chain = mi.group(3)
                rest = mi.group(4)
                param_types = _extract_param_types_v128(params_str)
                idx_types = re.findall(r"\b(Nat|Bool)\b", idx_chain)
                all_types = param_types + idx_types
            else:
                name = mno.group(1)
                params_str = mno.group(2).strip()
                rest = mno.group(3)
                all_types = _extract_param_types_v128(params_str)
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
                    "uninhabited_ctors": False,
                    "types": all_types,
                    "all_ground": True,
                    "allowed_tuples": set(),
                    "pinned_consts": [],
                    "eq_pairs": set(),
                }
                i = j
                continue

            if name not in _RESERVED_NAMES and ctors and arity == 0:
                arity0_ctors[name] = [_extract_ctor_arg_types_v128(c) for c in ctors]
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
                    colon_parts = _split_top_level_op_v128(c, (":",))
                    ret = colon_parts[-1].strip()
                    ret = _split_top_level_op_v128(ret, ("\u2192", "->"))[-1].strip()
                    toks = ret.split()
                    if len(toks) != arity + 1 or toks[0] != name:
                        valid_spec = False
                        break
                    args = tuple(_strip_outer_parens_v128(t) for t in toks[1:])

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
                        "uninhabited_ctors": False,
                        "types": all_types,
                        "all_ground": all_ground,
                        "allowed_tuples": allowed_tuples,
                        "pinned_consts": pinned_consts,
                        "eq_pairs": common_eq_pairs or set(),
                    }
            i = j
            continue
        i += 1

    zero_names = {nm for nm, sp in specs.items() if sp.get("zero_ctors")}
    direct_voids = {"False", "Empty", "PEmpty", "Fin 0", "Fin Nat.zero"} | zero_names
    inhabited_arity0: set[str] = set()
    all_arity0 = set(arity0_ctors.keys())
    for _ in range(len(all_arity0) + 2):
        changed = False
        for nm, ctor_list in arity0_ctors.items():
            if nm in inhabited_arity0:
                continue
            for arg_tys in ctor_list:
                ctor_ok = True
                for raw_aty in arg_tys:
                    decomposed = _decompose_wrapper_hyps_v128([raw_aty], {}, set(), set(), alias_map)
                    for sub_aty in decomposed:
                        aty = _unfold_prop_alias_v128(_norm_atom_ws_v128(sub_aty), alias_map)
                        if len(_split_top_level_op_v128(aty, ("\u2192", "->"))) >= 2:
                            continue
                        atoks = _split_app_args_v128(aty)
                        ht = atoks[0] if atoks else aty
                        if aty in direct_voids or ht in direct_voids:
                            ctor_ok = False
                            break
                        if ht in all_arity0 and ht not in inhabited_arity0:
                            ctor_ok = False
                            break
                    if not ctor_ok:
                        break
                if ctor_ok:
                    inhabited_arity0.add(nm)
                    changed = True
                    break
        if not changed:
            break

    for nm in all_arity0 - inhabited_arity0:
        specs[nm] = {
            "zero_ctors": False,
            "uninhabited_ctors": True,
            "types": [],
            "all_ground": True,
            "allowed_tuples": set(),
            "pinned_consts": [],
            "eq_pairs": set(),
        }
    return specs


def _extract_uninhabited_structures_v128(
    cleaned: str,
    ind_specs: dict[str, dict[str, Any]],
    prop_aliases: dict[str, tuple[list[str], str]],
) -> set[str]:
    struct_fields: dict[str, list[str]] = {}
    struct_bases: dict[str, list[str]] = {}
    all_hits = _find_top_level_keyword_positions_v128(cleaned, _TOP_DECL_KW_SET)
    for idx, (pos, kw) in enumerate(all_hits):
        if kw not in ("structure", "class"):
            continue
        end = all_hits[idx + 1][0] if idx + 1 < len(all_hits) else len(cleaned)
        chunk = cleaned[pos:end].strip()
        ms = _STRUCT_OR_CLASS_HEADER_RE.match(chunk)
        if not ms:
            continue
        sname = ms.group(1).strip()
        if sname in _RESERVED_NAMES:
            continue
        hdr_mid = ms.group(2) or ""
        body = ms.group(3) or ""

        bases: list[str] = []
        mext = re.search(r"\bextends\b(.+)", hdr_mid, re.DOTALL)
        if mext:
            ext_seg = mext.group(1)
            ext_seg = re.split(r"\b(?:deriving|where)\b", ext_seg)[0].strip()
            for part in _split_top_level_op_v128(ext_seg, (",",)):
                ptoks = _split_app_args_v128(part.strip())
                if ptoks:
                    bases.append(ptoks[0])
        struct_bases[sname] = bases

        fields: list[str] = []
        for line in body.splitlines():
            sl = line.strip()
            if not sl or sl.startswith("deriving"):
                continue
            sl = _CTOR_PREFIX_RE.sub("", sl).strip()
            if not sl:
                continue
            for semi_part in _split_top_level_op_v128(sl, (";",)):
                sp = semi_part.strip()
                if not sp:
                    continue
                if sp[0] in "({[":
                    extracted: list[str] = []
                    _extract_binders_from_segment_v128(sp, extracted, {}, set())
                    if extracted:
                        fields.extend(extracted)
                        continue
                sp_unwrapped = _strip_outer_delims_v128(sp)
                colon_pos = _find_top_level_colon_v128(sp_unwrapped)
                if colon_pos != -1:
                    fty = sp_unwrapped[colon_pos + 1 :].strip()
                    ap = _find_top_level_assign_v128(fty)
                    if ap != -1:
                        fty = fty[:ap].strip()
                    if fty:
                        fields.append(fty)
        struct_fields[sname] = fields

    uninhabited: set[str] = set()
    empty_ind_names = {
        nm for nm, sp in ind_specs.items()
        if sp.get("zero_ctors") or sp.get("uninhabited_ctors")
    }
    for _ in range(8):
        changed = False
        for sname in set(struct_fields) | set(struct_bases):
            if sname in uninhabited:
                continue
            if any(b in uninhabited or b in empty_ind_names for b in struct_bases.get(sname, ())):
                uninhabited.add(sname)
                changed = True
                continue
            for raw_fty in struct_fields.get(sname, ()):
                f_fin: dict[str, int] = {}
                f_nat: set[str] = set()
                f_int: set[str] = set()
                decomposed = _decompose_wrapper_hyps_v128([raw_fty], f_fin, f_nat, f_int, prop_aliases)
                is_bad = False
                for sub_fty in decomposed:
                    fty = _unfold_prop_alias_v128(_norm_atom_ws_v128(sub_fty), prop_aliases)
                    if len(_split_top_level_op_v128(fty, ("\u2192", "->"))) >= 2:
                        continue
                    head_tok = _split_app_args_v128(fty)[0] if _split_app_args_v128(fty) else fty
                    if (
                        fty in ("False", "Empty", "PEmpty", "Fin 0", "Fin Nat.zero")
                        or head_tok in empty_ind_names
                        or head_tok in uninhabited
                        or len(_check_atoms_contradictions_v128(
                            [fty], sname, f_fin, f_nat, f_int, prop_aliases, ind_specs, uninhabited
                        )) > 0
                    ):
                        is_bad = True
                        break
                if is_bad:
                    uninhabited.add(sname)
                    changed = True
                    break
        if not changed:
            break
    return uninhabited


def _check_inductive_and_struct_empties_v128(
    hyps: list[str],
    specs: dict[str, dict[str, Any]],
    uninhabited_structs: set[str],
    aliases: dict[str, tuple[list[str], str]],
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for raw_h in hyps:
        h_unfolded = _unfold_prop_alias_v128(_norm_atom_ws_v128(raw_h), aliases)
        if len(_split_top_level_op_v128(h_unfolded, ("\u2192", "->"))) >= 2:
            continue
        htoks = _split_app_args_v128(h_unfolded)
        if htoks and htoks[0] in uninhabited_structs:
            findings.append({
                "id": "V378",
                "code": "PREFLIGHT_UNINHABITED_STRUCT_OR_CLASS_HYP_V128",
                "snippet": h_unfolded[:80],
            })
            continue
        for name, sp in specs.items():
            all_types: list[str] = sp["types"]
            arity = len(all_types)
            if sp.get("uninhabited_ctors"):
                if h_unfolded == name or (htoks and htoks[0] == name):
                    findings.append({
                        "id": "V390" if (htoks and len(htoks) >= 2) else "V384",
                        "code": "PREFLIGHT_PARAM_OR_WRAPPER_INDUCTIVE_EMPTY_V128",
                        "snippet": h_unfolded[:80],
                    })
                continue
            if sp.get("zero_ctors"):
                if arity == 0:
                    if h_unfolded == name or (htoks and htoks[0] == name):
                        findings.append({
                            "id": "V350",
                            "code": "PREFLIGHT_ZERO_CTOR_INDUCTIVE_EMPTY_V128",
                            "snippet": h_unfolded[:80],
                        })
                else:
                    any_args = r"\s+".join([rf"(?:\d+|true|false|{_UID})"] * arity)
                    if re.fullmatch(rf"{re.escape(name)}\s+{any_args}", h_unfolded):
                        findings.append({
                            "id": "V350",
                            "code": "PREFLIGHT_ZERO_CTOR_INDUCTIVE_EMPTY_V128",
                            "snippet": h_unfolded[:80],
                        })
                continue

            arg_pats = [r"(\d+)" if t == "Nat" else r"(true|false)" for t in all_types]
            joined_args = r"\s+".join(arg_pats)
            m = re.fullmatch(rf"{re.escape(name)}\s+{joined_args}", h_unfolded)
            if not m:
                continue
            used = tuple(m.group(k) for k in range(1, arity + 1))
            if sp["all_ground"]:
                if used not in sp["allowed_tuples"]:
                    findings.append({
                        "id": "V344",
                        "code": "PREFLIGHT_GROUND_INDUCTIVE_EMPTY_V128",
                        "snippet": h_unfolded[:80],
                    })
                continue
            violated = False
            for k_idx, allowed_set in enumerate(sp["pinned_consts"]):
                if allowed_set is not None and used[k_idx] not in allowed_set:
                    findings.append({
                        "id": "V344",
                        "code": "PREFLIGHT_PINNED_CONST_INDUCTIVE_EMPTY_V128",
                        "snippet": h_unfolded[:80],
                    })
                    violated = True
                    break
            if violated:
                continue
            if any(used[p_idx] != used[q_idx] for p_idx, q_idx in sp["eq_pairs"]):
                findings.append({
                    "id": "V344",
                    "code": "PREFLIGHT_PARAM_DIAG_INDUCTIVE_EMPTY_V128",
                    "snippet": h_unfolded[:80],
                })
    return findings


def _find_transitive_order_cycles_v128(
    lt_edges: set[tuple[str, str]],
    le_edges: set[tuple[str, str]],
    eq_pairs: set[tuple[str, str]],
) -> list[tuple[str, str]]:
    eff_lt: set[tuple[str, str]] = set(lt_edges)
    adj: dict[str, set[str]] = {}

    def _add(a: str, b: str) -> None:
        adj.setdefault(a, set()).add(b)

    nodes: set[str] = set()
    for a, b in lt_edges:
        _add(a, b)
        nodes.add(a)
        nodes.add(b)
    for a, b in le_edges:
        _add(a, b)
        nodes.add(a)
        nodes.add(b)
    for a, b in eq_pairs:
        _add(a, b)
        _add(b, a)
        nodes.add(a)
        nodes.add(b)

    int_nodes: list[tuple[int, str]] = []
    for nd in nodes:
        if _SIGNED_INT_RE.match(nd):
            int_nodes.append((int(nd), nd))
    int_nodes.sort(key=lambda pair: pair[0])
    for idx_i in range(len(int_nodes)):
        val_i, str_i = int_nodes[idx_i]
        for idx_j in range(idx_i + 1, len(int_nodes)):
            val_j, str_j = int_nodes[idx_j]
            if val_i < val_j:
                eff_lt.add((str_i, str_j))
                _add(str_i, str_j)

    cycles: list[tuple[str, str]] = []
    for u, v in sorted(eff_lt):
        if u == v:
            continue
        visited: set[str] = {v}
        q: deque[str] = deque([v])
        found = False
        while q:
            cur = q.popleft()
            if cur == u:
                found = True
                break
            for nxt in adj.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        if found:
            cycles.append((u, v))
    return cycles


def _has_dbm_negative_cycle_v128(
    edges: list[tuple[str, str, int]],
    nodes: set[str],
) -> bool:
    if not edges:
        return False
    dist: dict[str, int] = {nd: 0 for nd in nodes}
    n_nodes = len(nodes)
    for _ in range(n_nodes - 1):
        updated = False
        for u, v, w in edges:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                updated = True
        if not updated:
            return False
    for u, v, w in edges:
        if dist[u] + w < dist[v]:
            return True
    return False


def _is_known_inhabited_domain_v128(
    ty: str,
    aliases: dict[str, tuple[list[str], str]],
) -> bool:
    t = _unfold_prop_alias_v128(_norm_atom_ws_v128(ty), aliases)
    if t in _INHABITED_CORE_TYPES:
        return True
    if re.fullmatch(r"Fin\s+[1-9]\d*", t):
        return True
    return False


def _is_branch_uninhabited_v128(
    branch: str,
    context_tag: str,
    fin_map: dict[str, int],
    nat_set: set[str],
    int_set: set[str],
    alias_map: dict[str, tuple[list[str], str]],
    ind_specs: dict[str, dict[str, Any]] | None,
    uninhabited_structs: set[str] | None,
) -> bool:
    decomposed = _decompose_wrapper_hyps_v128([branch], dict(fin_map), set(nat_set), set(int_set), alias_map)
    if ind_specs is not None or uninhabited_structs is not None:
        if _check_inductive_and_struct_empties_v128(
            decomposed, ind_specs or {}, uninhabited_structs or set(), alias_map
        ):
            return True
    if _check_atoms_contradictions_v128(
        decomposed, context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
    ):
        return True
    return False


def _canonicalize_prefix_rel_v128(atom: str) -> str:
    toks = _split_app_args_v128(atom)
    if len(toks) == 3 and toks[0] == "Eq":
        return f"{toks[1]} = {toks[2]}"
    if len(toks) == 4 and toks[0] == "@Eq":
        return f"{toks[2]} = {toks[3]}"
    if len(toks) == 3 and toks[0] == "Ne":
        return f"{toks[1]} \u2260 {toks[2]}"
    if len(toks) == 4 and toks[0] == "@Ne":
        return f"{toks[2]} \u2260 {toks[3]}"
    if len(toks) == 3 and toks[0] == "Iff":
        return f"{toks[1]} \u2194 {toks[2]}"
    if len(toks) == 3 and toks[0] in ("LT.lt", "Nat.lt", "Int.lt"):
        return f"{toks[1]} < {toks[2]}"
    if len(toks) == 3 and toks[0] in ("LE.le", "Nat.le", "Int.le"):
        return f"{toks[1]} \u2264 {toks[2]}"
    if len(toks) == 3 and toks[0] == "GT.gt":
        return f"{toks[1]} > {toks[2]}"
    if len(toks) == 3 and toks[0] == "GE.ge":
        return f"{toks[1]} \u2265 {toks[2]}"
    return atom


def _check_atoms_contradictions_v128(
    atoms: list[str],
    context_tag: str,
    fin_bounds: dict[str, int] | None = None,
    nat_vars: set[str] | None = None,
    int_vars: set[str] | None = None,
    aliases: dict[str, tuple[list[str], str]] | None = None,
    ind_specs: dict[str, dict[str, Any]] | None = None,
    uninhabited_structs: set[str] | None = None,
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    fin_map = fin_bounds or {}
    nat_set = nat_vars or set()
    int_set = int_vars or set()
    disc_int_vars = nat_set | int_set
    alias_map = aliases or {}
    expanded: list[str] = []
    for raw_a in atoms:
        cur = _unfold_prop_alias_v128(_unwrap_let_bindings_v128(raw_a), alias_map)
        while True:
            mex = _EXISTS_PREFIX_RE.match(cur)
            if mex:
                cur = _unfold_prop_alias_v128(_unwrap_let_bindings_v128(mex.group(1)), alias_map)
                continue
            fsp = _split_forall_prefix_v128(cur)
            if fsp is not None:
                cur = _unfold_prop_alias_v128(_unwrap_let_bindings_v128(fsp[1]), alias_map)
                continue
            break
        for conj in _split_top_level_op_v128(cur, ("\u2227", "/\\")):
            c_s = _unfold_prop_alias_v128(_strip_outer_parens_v128(conj), alias_map)
            if c_s:
                expanded.append(_canonicalize_prefix_rel_v128(c_s))

    pos_props: set[str] = set()
    neg_props: set[str] = set()
    eq_pairs_seen: set[tuple[str, str]] = set()
    ne_pairs_seen: set[tuple[str, str]] = set()
    lt_pairs_seen: set[tuple[str, str]] = set()
    le_pairs_seen: set[tuple[str, str]] = set()
    dbm_edges: list[tuple[str, str, int]] = []
    dbm_nodes: set[str] = {"__ZERO__"}

    for nv in nat_set:
        dbm_nodes.add(nv)
        dbm_edges.append((nv, "__ZERO__", 0))

    for a_s in expanded:
        arrow_parts = _split_top_level_op_v128(a_s, ("\u2192", "->"))
        if len(arrow_parts) >= 2:
            doms, codom = arrow_parts[:-1], arrow_parts[-1]
            if all(_is_known_inhabited_domain_v128(d, alias_map) for d in doms) and _is_branch_uninhabited_v128(
                codom, context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
            ):
                findings.append({
                    "id": "V391",
                    "code": "PREFLIGHT_UNINHABITED_ARROW_HYP_V128",
                    "snippet": a_s[:80],
                })
            continue

        disj = _split_top_level_op_v128(a_s, ("\u2228", "\\/"))
        if len(disj) >= 2:
            if all(
                _is_branch_uninhabited_v128(
                    d, context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
                for d in disj
            ):
                findings.append({"id": "V306", "code": "PREFLIGHT_OR_ALL_DISJUNCTS_CONTRADICTORY_V128", "snippet": a_s[:80]})
            continue

        sum_parts = _split_top_level_op_v128(a_s, ("\u2295",))
        if len(sum_parts) >= 2:
            if all(
                _is_branch_uninhabited_v128(
                    sp, context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
                for sp in sum_parts
            ):
                findings.append({"id": "V379", "code": "PREFLIGHT_DISJOINT_SUM_ALL_EMPTY_V128", "snippet": a_s[:80]})
            continue

        norm_a = _norm_atom_ws_v128(a_s)

        stoks = _split_app_args_v128(norm_a)
        if len(stoks) == 3 and stoks[0] == "Or":
            if (
                _is_branch_uninhabited_v128(
                    stoks[1], context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
                and _is_branch_uninhabited_v128(
                    stoks[2], context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
            ):
                findings.append({"id": "V385", "code": "PREFLIGHT_PREFIX_OR_ALL_EMPTY_V128", "snippet": a_s[:80]})
                continue

        if len(stoks) == 3 and stoks[0] in ("Sum", "PSum", "Except"):
            if (
                _is_branch_uninhabited_v128(
                    stoks[1], context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
                and _is_branch_uninhabited_v128(
                    stoks[2], context_tag, fin_map, nat_set, int_set, alias_map, ind_specs, uninhabited_structs
                )
            ):
                findings.append({"id": "V379", "code": "PREFLIGHT_DISJOINT_SUM_ALL_EMPTY_V128", "snippet": a_s[:80]})
                continue

        if norm_a in ("False", "Empty", "PEmpty", "Fin 0", "Fin Nat.zero"):
            findings.append({"id": "V342", "code": "PREFLIGHT_DIRECT_VOID_ATOM_V128", "snippet": a_s[:80]})
            continue

        mneg = re.match(r"\A(?:\u00ac|Not\s+)\s*(.+)\Z", norm_a)
        if mneg:
            inner_neg = _canonicalize_prefix_rel_v128(
                _norm_atom_ws_v128(_unfold_prop_alias_v128(mneg.group(1), alias_map))
            )
            if inner_neg == "True":
                findings.append({"id": "V342", "code": "PREFLIGHT_NOT_TRUE_VACUOUS_V128", "snippet": a_s[:80]})
                continue
            mrefl = re.match(r"\A(.+?)\s*(=|<=|\u2264|>=|\u2265)\s*(.+?)\Z", inner_neg)
            if mrefl and _strip_type_ascription_v128(mrefl.group(1)) == _strip_type_ascription_v128(mrefl.group(3)):
                findings.append({"id": "V391", "code": "PREFLIGHT_NEGATED_REFLEXIVE_TAUTOLOGY_V128", "snippet": a_s[:80]})
                continue
            neg_props.add(inner_neg)
            continue
        else:
            pos_props.add(norm_a)

        miff = re.match(r"\A(True|False)\s*(?:\u2194|<->)\s*(True|False)\Z", norm_a)
        if miff and miff.group(1) != miff.group(2):
            findings.append({"id": "V391", "code": "PREFLIGHT_TRUE_IFF_FALSE_VACUOUS_V128", "snippet": a_s[:80]})
            continue

        msucc = _NAT_SUCC_ZERO_RE.match(norm_a)
        if msucc:
            explicit_succ = (msucc.group(3) is not None) or (msucc.group(6) is not None)
            var_cand = next((g for g in msucc.groups() if g is not None), None)
            if explicit_succ or (var_cand is not None and var_cand in nat_set):
                findings.append({"id": "V357", "code": "PREFLIGHT_NAT_SUCC_ZERO_CONTRA_V128", "snippet": a_s[:80]})
                continue

        mrel = re.match(r"\A(.+?)\s*(<=|\u2264|>=|\u2265|\u2260|!=|<|>|=)\s*(.+?)\Z", a_s)
        if mrel:
            lraw, op, rraw = mrel.group(1).strip(), mrel.group(2), mrel.group(3).strip()
            lnorm, rnorm = _norm_atom_ws_v128(lraw), _norm_atom_ws_v128(rraw)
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

            laff = _parse_affine_var_const_v128(lnorm, disc_int_vars)
            raff = _parse_affine_var_const_v128(rnorm, disc_int_vars)
            if laff is not None and raff is not None:
                lv, lc = laff
                rv, rc = raff
                dbm_nodes.add(lv)
                dbm_nodes.add(rv)
                if op in ("<=", "\u2264"):
                    dbm_edges.append((rv, lv, rc - lc))
                elif op == "<":
                    dbm_edges.append((rv, lv, rc - lc - 1))
                elif op in (">=", "\u2265"):
                    dbm_edges.append((lv, rv, lc - rc))
                elif op == ">":
                    dbm_edges.append((lv, rv, lc - rc - 1))
                elif op == "=":
                    dbm_edges.append((rv, lv, rc - lc))
                    dbm_edges.append((lv, rv, lc - rc))

            ldiff = _parse_var_diff_v128(lnorm, disc_int_vars)
            if ldiff is not None and _SIGNED_INT_RE.match(rnorm):
                u_v, v_v = ldiff
                c_w = int(rnorm)
                dbm_nodes.add(u_v)
                dbm_nodes.add(v_v)
                if op in ("<=", "\u2264"):
                    dbm_edges.append((v_v, u_v, c_w))
                elif op == "<":
                    dbm_edges.append((v_v, u_v, c_w - 1))
                elif op in (">=", "\u2265"):
                    dbm_edges.append((u_v, v_v, -c_w))
                elif op == ">":
                    dbm_edges.append((u_v, v_v, -c_w - 1))
                elif op == "=":
                    dbm_edges.append((v_v, u_v, c_w))
                    dbm_edges.append((u_v, v_v, -c_w))
            rdiff = _parse_var_diff_v128(rnorm, disc_int_vars)
            if rdiff is not None and _SIGNED_INT_RE.match(lnorm):
                u_v, v_v = rdiff
                c_w = int(lnorm)
                dbm_nodes.add(u_v)
                dbm_nodes.add(v_v)
                if op in ("<=", "\u2264"):
                    dbm_edges.append((u_v, v_v, -c_w))
                elif op == "<":
                    dbm_edges.append((u_v, v_v, -c_w - 1))
                elif op in (">=", "\u2265"):
                    dbm_edges.append((v_v, u_v, c_w))
                elif op == ">":
                    dbm_edges.append((v_v, u_v, c_w - 1))
                elif op == "=":
                    dbm_edges.append((v_v, u_v, c_w))
                    dbm_edges.append((u_v, v_v, -c_w))

            if op in ("<", ">") and lnorm == rnorm:
                findings.append({"id": "V349", "code": "PREFLIGHT_STRICT_ORDER_IRREFL_V128", "snippet": a_s[:80]})
                continue

            if (op == "<" and rnorm == "0" and lnorm in nat_set) or (
                op == ">" and lnorm == "0" and rnorm in nat_set
            ):
                findings.append({"id": "V349", "code": "PREFLIGHT_NAT_LT_ZERO_V128", "snippet": a_s[:80]})
                continue

            if (op == "<" and _is_nat_sum_containing_v128(lnorm, rnorm, nat_set)) or (
                op == ">" and _is_nat_sum_containing_v128(rnorm, lnorm, nat_set)
            ):
                findings.append({"id": "V386", "code": "PREFLIGHT_NAT_ADD_LT_TERM_CONTRA_V128", "snippet": a_s[:80]})
                continue

            if op in ("=", "<=", "\u2264", "<", ">=", "\u2265", ">"):
                llin = _parse_linear_expr_v128(lnorm, disc_int_vars)
                rlin = _parse_linear_expr_v128(rnorm, disc_int_vars)
                if llin is not None and rlin is not None:
                    lc_map, l_const = llin
                    rc_map, r_const = rlin
                    net_coeffs: dict[str, int] = {}
                    for vnm in set(lc_map) | set(rc_map):
                        val_c = lc_map.get(vnm, 0) - rc_map.get(vnm, 0)
                        if val_c != 0:
                            net_coeffs[vnm] = val_c
                    net_rhs = r_const - l_const
                    if not net_coeffs:
                        const_contra = (
                            (op == "=" and net_rhs != 0)
                            or (op in ("<=", "\u2264") and 0 > net_rhs)
                            or (op == "<" and 0 >= net_rhs)
                            or (op in (">=", "\u2265") and 0 < net_rhs)
                            or (op == ">" and 0 <= net_rhs)
                        )
                        if const_contra:
                            findings.append({"id": "V392", "code": "PREFLIGHT_LINEAR_INEQ_CANCEL_CONTRA_V128", "snippet": a_s[:80]})
                            continue
                    else:
                        if op == "=":
                            g_val = 0
                            for cv in net_coeffs.values():
                                g_val = math.gcd(g_val, abs(cv))
                            if g_val >= 2 and (net_rhs % g_val) != 0:
                                findings.append({"id": "V386", "code": "PREFLIGHT_LINEAR_GCD_PARITY_CONTRA_V128", "snippet": a_s[:80]})
                                continue
                        if all(vnm in nat_set for vnm in net_coeffs):
                            if all(cv > 0 for cv in net_coeffs.values()):
                                if (op in ("=", "<=", "\u2264") and net_rhs < 0) or (op == "<" and net_rhs <= 0):
                                    findings.append({"id": "V392", "code": "PREFLIGHT_NAT_LINEAR_SUM_CONTRA_V128", "snippet": a_s[:80]})
                                    continue
                            elif all(cv < 0 for cv in net_coeffs.values()):
                                if (op in ("=", ">=", "\u2265") and net_rhs > 0) or (op == ">" and net_rhs >= 0):
                                    findings.append({"id": "V392", "code": "PREFLIGHT_NAT_LINEAR_SUM_CONTRA_V128", "snippet": a_s[:80]})
                                    continue

            msa_l = _SELF_ADD_RE.match(lnorm)
            if msa_l and op == "=" and msa_l.group(1) in disc_int_vars and _SIGNED_INT_RE.match(rnorm):
                if int(rnorm) % 2 != 0:
                    findings.append({"id": "V380", "code": "PREFLIGHT_SELF_ADD_PARITY_CONTRA_V128", "snippet": a_s[:80]})
                    continue
            msa_r = _SELF_ADD_RE.match(rnorm)
            if msa_r and op == "=" and msa_r.group(1) in disc_int_vars and _SIGNED_INT_RE.match(lnorm):
                if int(lnorm) % 2 != 0:
                    findings.append({"id": "V380", "code": "PREFLIGHT_SELF_ADD_PARITY_CONTRA_V128", "snippet": a_s[:80]})
                    continue

            l_nsum = _parse_nat_sum_const_lower_bound_v128(lnorm, nat_set)
            if l_nsum is not None and _SIGNED_INT_RE.match(rnorm):
                c_r = int(rnorm)
                if (op in ("=", "<=", "\u2264") and c_r < l_nsum) or (op == "<" and c_r <= l_nsum):
                    findings.append({"id": "V380", "code": "PREFLIGHT_NAT_SUM_CONST_CONTRA_V128", "snippet": a_s[:80]})
                    continue
            r_nsum = _parse_nat_sum_const_lower_bound_v128(rnorm, nat_set)
            if r_nsum is not None and _SIGNED_INT_RE.match(lnorm):
                c_l = int(lnorm)
                if (op in ("=", ">=", "\u2265") and c_l < r_nsum) or (op == ">" and c_l <= r_nsum):
                    findings.append({"id": "V380", "code": "PREFLIGHT_NAT_SUM_CONST_CONTRA_V128", "snippet": a_s[:80]})
                    continue

            l_mul = _parse_var_mul_const_v128(lnorm)
            r_mul = _parse_var_mul_const_v128(rnorm)
            if l_mul is not None and _SIGNED_INT_RE.match(rnorm):
                _v, k_val = l_mul
                c_val = int(rnorm)
                if k_val == 0 and (
                    (op == "=" and c_val != 0)
                    or (op == ">" and c_val >= 0)
                    or (op in (">=", "\u2265") and c_val >= 1)
                ):
                    findings.append({"id": "V375", "code": "PREFLIGHT_ZERO_MUL_CONTRA_V128", "snippet": a_s[:80]})
                    continue
                if op == "=" and abs(k_val) >= 2 and (c_val % abs(k_val)) != 0 and _v in disc_int_vars:
                    findings.append({"id": "V375", "code": "PREFLIGHT_PARITY_MUL_CONTRA_V128", "snippet": a_s[:80]})
                    continue
            if r_mul is not None and _SIGNED_INT_RE.match(lnorm):
                _v, k_val = r_mul
                c_val = int(lnorm)
                if k_val == 0 and (
                    (op == "=" and c_val != 0)
                    or (op == "<" and c_val >= 0)
                    or (op in ("<=", "\u2264") and c_val >= 1)
                ):
                    findings.append({"id": "V375", "code": "PREFLIGHT_ZERO_MUL_CONTRA_V128", "snippet": a_s[:80]})
                    continue
                if op == "=" and abs(k_val) >= 2 and (c_val % abs(k_val)) != 0 and _v in disc_int_vars:
                    findings.append({"id": "V375", "code": "PREFLIGHT_PARITY_MUL_CONTRA_V128", "snippet": a_s[:80]})
                    continue

            if _SELF_SUB_RE.match(lnorm) and _SIGNED_INT_RE.match(rnorm):
                c_val = int(rnorm)
                if (
                    (op == "=" and c_val != 0)
                    or (op == ">" and c_val >= 0)
                    or (op in (">=", "\u2265") and c_val >= 1)
                ):
                    findings.append({"id": "V375", "code": "PREFLIGHT_SELF_SUB_CONTRA_V128", "snippet": a_s[:80]})
                    continue
            if _SELF_SUB_RE.match(rnorm) and _SIGNED_INT_RE.match(lnorm):
                c_val = int(lnorm)
                if (
                    (op == "=" and c_val != 0)
                    or (op == "<" and c_val >= 0)
                    or (op in ("<=", "\u2264") and c_val >= 1)
                ):
                    findings.append({"id": "V375", "code": "PREFLIGHT_SELF_SUB_CONTRA_V128", "snippet": a_s[:80]})
                    continue

            l_off = _parse_var_plus_const_v128(lnorm)
            r_off = _parse_var_plus_const_v128(rnorm)
            if l_off is not None and l_off[1] >= 1:
                v_l, k_l = l_off
                if rnorm == v_l and op in ("=", "<=", "\u2264", "<"):
                    findings.append({"id": "V369", "code": "PREFLIGHT_SELF_OFFSET_ORDER_CONTRA_V128", "snippet": a_s[:80]})
                    continue
                if v_l in nat_set and _SIGNED_INT_RE.match(rnorm):
                    c_r = int(rnorm)
                    if (op in ("=", "<=", "\u2264") and k_l > c_r) or (op == "<" and k_l >= c_r):
                        findings.append({"id": "V369", "code": "PREFLIGHT_NAT_LINEAR_OFFSET_CONTRA_V128", "snippet": a_s[:80]})
                        continue
            if r_off is not None and r_off[1] >= 1:
                v_r, k_r = r_off
                if lnorm == v_r and op in ("=", ">=", "\u2265", ">"):
                    findings.append({"id": "V369", "code": "PREFLIGHT_SELF_OFFSET_ORDER_CONTRA_V128", "snippet": a_s[:80]})
                    continue
                if v_r in nat_set and _SIGNED_INT_RE.match(lnorm):
                    c_l = int(lnorm)
                    if (op in ("=", ">=", "\u2265") and k_r > c_l) or (op == ">" and k_r >= c_l):
                        findings.append({"id": "V369", "code": "PREFLIGHT_NAT_LINEAR_OFFSET_CONTRA_V128", "snippet": a_s[:80]})
                        continue

            ml_mod = _VAR_MOD_CONST_RE.match(lnorm)
            mr_mod = _VAR_MOD_CONST_RE.match(rnorm)
            if ml_mod and ml_mod.group(1) in nat_set and _SIGNED_INT_RE.match(rnorm):
                m_val, r_val = int(ml_mod.group(2)), int(rnorm)
                if m_val >= 1 and (
                    (op in ("=", ">=", "\u2265") and r_val >= m_val)
                    or (op == ">" and r_val + 1 >= m_val)
                ):
                    findings.append({"id": "V369", "code": "PREFLIGHT_NAT_MOD_OOB_CONTRA_V128", "snippet": a_s[:80]})
                    continue
            if mr_mod and mr_mod.group(1) in nat_set and _SIGNED_INT_RE.match(lnorm):
                m_val, l_val = int(mr_mod.group(2)), int(lnorm)
                if m_val >= 1 and (
                    (op in ("=", "<=", "\u2264") and l_val >= m_val)
                    or (op == "<" and l_val + 1 >= m_val)
                ):
                    findings.append({"id": "V369", "code": "PREFLIGHT_NAT_MOD_OOB_CONTRA_V128", "snippet": a_s[:80]})
                    continue

            ms1, ms2 = _STR_TAG_RE.match(_strip_outer_parens_v128(lraw)), _STR_TAG_RE.match(_strip_outer_parens_v128(rraw))
            if ms1 and ms2:
                same = ms1.group(1) == ms2.group(1)
                if (op == "=" and not same) or (op in ("\u2260", "!=") and same):
                    findings.append({"id": "V338", "code": "PREFLIGHT_STRING_LITERAL_DISJOINT_V128", "snippet": a_s[:80]})
                    continue

            mc1, mc2 = _CHR_TAG_RE.match(_strip_outer_parens_v128(lraw)), _CHR_TAG_RE.match(_strip_outer_parens_v128(rraw))
            if mc1 and mc2:
                same = mc1.group(1) == mc2.group(1)
                if (op == "=" and not same) or (op in ("\u2260", "!=") and same):
                    findings.append({"id": "V338", "code": "PREFLIGHT_CHAR_LITERAL_DISJOINT_V128", "snippet": a_s[:80]})
                    continue

            if op == "=":
                ct1, ct2 = _constructor_tag_v128(lraw), _constructor_tag_v128(rraw)
                if ct1 is not None and ct2 is not None and ct1[0] == ct2[0] and ct1[1] != ct2[1]:
                    findings.append({
                        "id": "V343",
                        "code": f"PREFLIGHT_{ct1[0].upper()}_CTOR_DISJOINT_V128",
                        "snippet": a_s[:80],
                    })
                    continue

            lt = _parse_typed_literal_v128(lraw)
            rt = _parse_typed_literal_v128(rraw)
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
                            "code": "PREFLIGHT_MODULAR_TYPED_LIT_CONTRA_V128" if is_fixed else "PREFLIGHT_TYPED_SIGNED_INT_CONTRA_V128",
                            "snippet": a_s[:80],
                        })
                        continue

            if op in ("\u2260", "!=") and _strip_type_ascription_v128(lraw) == _strip_type_ascription_v128(rraw):
                findings.append({"id": "V337", "code": "PREFLIGHT_SELF_NE_CONTRA_V128", "snippet": a_s[:80]})
                continue

        mq = _QUAD_SQ_RE.match(a_s)
        if mq:
            k_str = mq.group(2) or mq.group(3) or mq.group(6) or mq.group(7)
            if k_str is not None:
                k_val = int(k_str)
                root = math.isqrt(k_val)
                if root * root != k_val:
                    findings.append({"id": "V328", "code": "PREFLIGHT_NAT_QUADRATIC_NONRESIDUE_V128", "snippet": a_s[:80]})

        if _POW_ZERO_RE.match(a_s):
            findings.append({"id": "V328", "code": "PREFLIGHT_NAT_POS_POW_EQ_ZERO_V128", "snippet": a_s[:80]})

        mbeq = _BEQ_GROUND_RE.match(a_s)
        if mbeq:
            lhs_b, rhs_b, expect_b = mbeq.group(1), mbeq.group(2), mbeq.group(3)
            if (lhs_b == rhs_b) != (expect_b == "true"):
                findings.append({"id": "V329", "code": "PREFLIGHT_BEQ_GROUND_CONTRA_V128", "snippet": a_s[:80]})

        mbool = _BOOL_BINOP_RE.match(a_s)
        if mbool:
            b1, op_b, b2, expect_b = (mbool.group(1) == "true"), mbool.group(2), (mbool.group(3) == "true"), (mbool.group(4) == "true")
            actual_b = (b1 and b2) if op_b == "&&" else (b1 or b2)
            if actual_b != expect_b:
                findings.append({"id": "V329", "code": "PREFLIGHT_BOOL_BINOP_GROUND_CONTRA_V128", "snippet": a_s[:80]})

        mprod = _PROD_TUPLE_EQ_RE.match(a_s)
        if mprod and (mprod.group(1), mprod.group(2)) != (mprod.group(3), mprod.group(4)):
            findings.append({"id": "V329", "code": "PREFLIGHT_PROD_TUPLE_DISJOINT_V128", "snippet": a_s[:80]})

        mfeq = _FIN_VAL_EQ_RE.match(a_s)
        if mfeq:
            vname = mfeq.group(1) or mfeq.group(4)
            rval_s = mfeq.group(2) or mfeq.group(3)
            if vname in fin_map and rval_s is not None and int(rval_s) >= fin_map[vname]:
                findings.append({"id": "V329", "code": "PREFLIGHT_FIN_VAL_OOB_CONTRA_V128", "snippet": a_s[:80]})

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
                findings.append({"id": "V329", "code": "PREFLIGHT_FIN_VAL_OOB_CONTRA_V128", "snippet": a_s[:80]})

    for clash in sorted(pos_props & neg_props):
        findings.append({
            "id": "V342",
            "code": "PREFLIGHT_CROSS_HYP_NEG_CONTRA_V128",
            "snippet": f"{clash} / not {clash}"[:80],
        })
    for eq_clash in sorted(eq_pairs_seen & ne_pairs_seen):
        findings.append({
            "id": "V342",
            "code": "PREFLIGHT_CROSS_HYP_EQ_NE_CONTRA_V128",
            "snippet": f"{eq_clash[0]} = {eq_clash[1]} / != "[:80],
        })

    for u, v in _find_transitive_order_cycles_v128(lt_pairs_seen, le_pairs_seen, eq_pairs_seen):
        findings.append({
            "id": "V362",
            "code": "PREFLIGHT_TRANSITIVE_OR_CONST_ORDER_CYCLE_V128",
            "snippet": f"{u} < {v} ->* {u}"[:80],
        })

    if _has_dbm_negative_cycle_v128(dbm_edges, dbm_nodes):
        findings.append({
            "id": "V386",
            "code": "PREFLIGHT_DBM_DIFF_CYCLE_CONTRA_V128",
            "snippet": context_tag[:80],
        })

    for v in sorted(disc_int_vars):
        lows = [int(a) for (a, b) in lt_pairs_seen if b == v and _SIGNED_INT_RE.match(a)]
        highs = [int(b) for (a, b) in lt_pairs_seen if a == v and _SIGNED_INT_RE.match(b)]
        if lows and highs and min(highs) <= max(lows) + 1:
            findings.append({
                "id": "V375",
                "code": "PREFLIGHT_INT_GAP_ORDER_CONTRA_V128",
                "snippet": f"{max(lows)} < {v} < {min(highs)}"[:80],
            })

    return findings


def _extract_theorem_hyps_and_types_v128(
    header: str,
) -> tuple[list[str], dict[str, int], set[str], set[str], set[str]]:
    hyps: list[str] = []
    fin_bounds: dict[str, int] = {}
    nat_vars: set[str] = set()
    int_vars: set[str] = set()
    binder_names: set[str] = set()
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
                _extract_binders_from_segment_v128(
                    header[i:j], hyps, fin_bounds, nat_vars, int_vars=int_vars, binder_names=binder_names
                )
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
        ret_type = _unwrap_let_bindings_v128(header[top_colon + 1 :].strip())
        while True:
            fsp = _split_forall_prefix_v128(ret_type)
            if fsp is None:
                break
            binders_seg, body_seg = fsp
            _extract_binders_from_segment_v128(
                binders_seg, hyps, fin_bounds, nat_vars, int_vars=int_vars, binder_names=binder_names
            )
            ret_type = _unwrap_let_bindings_v128(body_seg)
        arrow_parts = _split_top_level_op_v128(ret_type, ("\u2192", "->"))
        if len(arrow_parts) >= 2:
            for ap_part in arrow_parts[:-1]:
                hyps.append(ap_part.strip())
    return hyps, fin_bounds, nat_vars, int_vars, binder_names


def count_formal_theorems_v128(lean_src: Any) -> int:
    if type(lean_src) is not str:
        return 0
    cleaned = _strip_comments_and_redact_lits_v128(lean_src)
    return len(_find_top_level_keyword_positions_v128(cleaned, frozenset({"theorem", "lemma"})))


def preflight_scan_v128_vectors(lean_src: Any) -> list[dict[str, str]]:
    if type(lean_src) is not str:
        return [{"id": "V279", "code": "PREFLIGHT_INVALID_NON_STR_SOURCE", "snippet": type(lean_src).__name__}]
    findings: list[dict[str, str]] = []

    mtrojan = _TROJAN_BIDI_SURR_RE.search(lean_src)
    if mtrojan:
        findings.append({
            "id": "V347",
            "code": "PREFLIGHT_TROJAN_BIDI_OR_SURROGATE_V128",
            "snippet": f"U+{ord(mtrojan.group(0)):04X}",
        })

    cleaned = _strip_comments_and_redact_lits_v128(lean_src)

    for m in _ESCAPE_ATTR_RE.finditer(cleaned):
        findings.append({"id": "V351", "code": "PREFLIGHT_KERNEL_ESCAPE_ATTR_V128", "snippet": m.group(0)[:80]})
    for m in _UNSAFE_OPTION_RE.finditer(cleaned):
        findings.append({"id": "V359", "code": "PREFLIGHT_UNSAFE_SET_OPTION_V128", "snippet": m.group(0)[:80]})
    for m in _UNSOUND_PRIM_RE.finditer(cleaned):
        findings.append({"id": "V359", "code": "PREFLIGHT_UNSOUND_PRIMITIVE_V128", "snippet": m.group(0)[:80]})
    for m in _AXIOM_OR_UNSAFE_DECL_RE.finditer(cleaned):
        findings.append({"id": "V353", "code": "PREFLIGHT_AXIOM_OR_UNSAFE_DECL_V128", "snippet": m.group(0).strip()[:80]})
    for m in _META_ESCAPE_CMD_RE.finditer(cleaned):
        findings.append({"id": "V353", "code": "PREFLIGHT_META_ESCAPE_CMD_V128", "snippet": m.group(0)[:80]})

    for pos, kw in _find_top_level_keyword_positions_v128(cleaned, _SYNTAX_HIJACK_KW_SET):
        findings.append({
            "id": "V359",
            "code": "PREFLIGHT_SYNTAX_OR_NOTATION_HIJACK_V128",
            "snippet": cleaned[pos : pos + 60].replace("\n", " ").strip(),
        })

    prop_aliases = _extract_prop_aliases_v128(cleaned)
    findings.extend(_check_core_instance_hijack_v128(cleaned, prop_aliases))

    ind_specs = _extract_inductive_specs_v128(cleaned, prop_aliases)
    uninhabited_structs = _extract_uninhabited_structures_v128(cleaned, ind_specs, prop_aliases)

    all_top_hits = _find_top_level_keyword_positions_v128(cleaned, _TOP_DECL_KW_SET)
    for idx, (st, kw) in enumerate(all_top_hits):
        if kw not in ("theorem", "lemma", "example"):
            continue
        end = all_top_hits[idx + 1][0] if idx + 1 < len(all_top_hits) else len(cleaned)
        chunk = cleaned[st:end]
        header_end = _find_header_end_v128(chunk)
        header = chunk[:header_end]
        hyps, fin_bounds, nat_vars, int_vars, binder_names = _extract_theorem_hyps_and_types_v128(header)
        inc_hyps, inc_fin, inc_nat, inc_int = _collect_scoped_vars_v128(cleaned, st, chunk, binder_names)
        fin_bounds.update(inc_fin)
        nat_vars.update(inc_nat)
        int_vars.update(inc_int)
        all_hyps = _decompose_wrapper_hyps_v128(inc_hyps + hyps, fin_bounds, nat_vars, int_vars, prop_aliases)
        if all_hyps:
            findings.extend(_check_inductive_and_struct_empties_v128(all_hyps, ind_specs, uninhabited_structs, prop_aliases))
            findings.extend(
                _check_atoms_contradictions_v128(
                    all_hyps, header.strip(), fin_bounds, nat_vars, int_vars, prop_aliases, ind_specs, uninhabited_structs
                )
            )

    return findings


def _encode_length_prefixed(fields: tuple[str, ...]) -> bytes:
    return b"".join(f"{len(f.encode('utf-8'))}:".encode("ascii") + f.encode("utf-8") + b"|" for f in fields)


def _validate_hmac_key_v128(secret_key: Any) -> str | None:
    if type(secret_key) not in (bytes, bytearray):
        return "INVALID_HMAC_KEY_SUBCLASS_OR_TYPE"
    if len(secret_key) < MIN_HMAC_KEY_BYTES:
        return "WEAK_OR_MISSING_HMAC_KEY"
    if len(set(secret_key)) < MIN_HMAC_KEY_UNIQUE_BYTES:
        return "DEGENERATE_LOW_ENTROPY_HMAC_KEY"
    return None


def _validate_semver_v128(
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


def compute_receipt_hmac_sha256_v128(
    secret_key: bytes, schema: str, verification_scope: str, lean_version: str,
    source_sha256: str, axioms_sha256: str, formal_theorems: int,
    trust_level: int = 0, warning_as_error: bool = True, preflight_findings_count: int = 0,
    sorry_ax_count: int = 0, duplicate_axiom_decls: int = 0, unexpected_axiom_decls: int = 0,
    malformed_axiom_decls: int = 0, diagnostic_taint_lines: int = 0,
) -> str:
    key_err = _validate_hmac_key_v128(secret_key)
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


def build_canonical_kenv_v128_receipt(
    secret_key: bytes, lean_version: str, source_sha256: str, axioms_sha256: str,
    formal_theorems: int, trust_level: int = 0, warning_as_error: bool = True,
    preflight_findings_count: int = 0, allow_prerelease: bool = False,
    allow_build_metadata: bool = False,
) -> str:
    if type(allow_prerelease) is not bool or type(allow_build_metadata) is not bool:
        raise ValueError("INVALID_BOOL_FLAG_PARAM")
    ver_err = _validate_semver_v128(lean_version, allow_prerelease, allow_build_metadata)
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
    mac = compute_receipt_hmac_sha256_v128(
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


def _check_json_depth_and_strings_iterative_v128(raw: str) -> None:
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


def _strict_canonical_json_loads_v128(raw: str) -> dict[str, Any]:
    if _FORBIDDEN_CTRL_SURR_ZS_RE.search(raw):
        raise ValueError("CONTROL_CHAR_BIDI_TAG_ZS_OR_INVISIBLE_SMUGGLING")
    if "\\" in raw:
        raise ValueError("JSON_ESCAPE_SMUGGLING_FORBIDDEN")
    _check_json_depth_and_strings_iterative_v128(raw)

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


def verify_kenv_v128_receipt(
    receipt_line: str, hmac_secret_key: bytes,
    expected_source_sha256: Any = None, expected_axioms_sha256: Any = None,
    expected_lean_version: Any = None, min_formal_theorems: Any = 1,
    allow_prerelease: Any = False, allow_build_metadata: Any = False,
) -> dict[str, Any]:
    key_err = _validate_hmac_key_v128(hmac_secret_key)
    if key_err is not None:
        return {"ok": False, "score_bps": -26000, "error": key_err}
    if type(allow_prerelease) is not bool or type(allow_build_metadata) is not bool:
        return {"ok": False, "score_bps": -29000, "error": "INVALID_BOOL_FLAG_PARAM"}
    if type(min_formal_theorems) is not int or min_formal_theorems < 1 or min_formal_theorems > MAX_FORMAL_THEOREMS:
        return {"ok": False, "score_bps": -29000, "error": "INVALID_MIN_FORMAL_THEOREMS_PARAM"}
    if expected_lean_version is not None:
        exp_ver_err = _validate_semver_v128(expected_lean_version, allow_prerelease, allow_build_metadata)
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
        rec = _strict_canonical_json_loads_v128(receipt_line[len(EXPECTED_PREFIX):])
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
    if keys - EXPECTED_RECEIPT_KEYS_V128:
        return {"ok": False, "score_bps": -26000, "error": "UNAUTHENTICATED_EXTRA_JSON_FIELDS"}
    if EXPECTED_RECEIPT_KEYS_V128 - keys:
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
    ver_err = _validate_semver_v128(lver, allow_prerelease, allow_build_metadata)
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
    expected_mac = compute_receipt_hmac_sha256_v128(
        hmac_secret_key, EXPECTED_SCHEMA, EXPECTED_SCOPE, lver, src_sha, ax_sha, ft,
        trust_level=0, warning_as_error=True, preflight_findings_count=0,
    )
    if not (type(provided_mac) is str and _HEX64_RE.match(provided_mac) and hmac.compare_digest(provided_mac, expected_mac)):
        return {"ok": False, "score_bps": -26000, "error": "INVALID_KEYED_HMAC"}

    return {"ok": True, "score_bps": proofgate_v128_zerodunder_k3s4_gate_bps(1, 1, 100, 100, 100), "hmac_valid": True}


def audit_and_seal_lean_source_v128(
    lean_src: Any, secret_key: Any, lean_version: Any,
    axioms_sha256: Any, formal_theorems: Any,
    allow_prerelease: Any = False, allow_build_metadata: Any = False,
) -> dict[str, Any]:
    findings = preflight_scan_v128_vectors(lean_src)
    if findings:
        return {
            "ok": False,
            "score_bps": proofgate_v128_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": "PREFLIGHT_REJECTED",
            "preflight_findings_count": len(findings),
            "findings": findings,
            "receipt": None,
        }
    actual_theorems = count_formal_theorems_v128(lean_src)
    if type(formal_theorems) is not int or formal_theorems < 1 or formal_theorems > actual_theorems:
        return {
            "ok": False,
            "score_bps": proofgate_v128_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE",
            "actual_theorems": actual_theorems,
            "preflight_findings_count": 0,
            "findings": [],
            "receipt": None,
        }
    try:
        source_bytes = lean_src.encode("utf-8")
    except UnicodeEncodeError:
        return {
            "ok": False,
            "score_bps": proofgate_v128_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": "INVALID_UTF8_SURROGATE_SOURCE",
            "preflight_findings_count": 1,
            "findings": [{"id": "V347", "code": "PREFLIGHT_INVALID_UTF8_SOURCE_V128", "snippet": "surrogate"}],
            "receipt": None,
        }
    source_sha256 = hashlib.sha256(source_bytes).hexdigest()
    try:
        receipt = build_canonical_kenv_v128_receipt(
            secret_key=secret_key,
            lean_version=lean_version,
            source_sha256=source_sha256,
            axioms_sha256=axioms_sha256,
            formal_theorems=formal_theorems,
            trust_level=0,
            warning_as_error=True,
            preflight_findings_count=0,
            allow_prerelease=allow_prerelease,
            allow_build_metadata=allow_build_metadata,
        )
    except ValueError as exc:
        return {
            "ok": False,
            "score_bps": proofgate_v128_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
            "error": str(exc),
            "preflight_findings_count": 0,
            "findings": [],
            "receipt": None,
        }
    ver = verify_kenv_v128_receipt(
        receipt_line=receipt,
        hmac_secret_key=secret_key,
        expected_source_sha256=source_sha256,
        expected_axioms_sha256=axioms_sha256,
        expected_lean_version=lean_version,
        min_formal_theorems=1,
        allow_prerelease=allow_prerelease,
        allow_build_metadata=allow_build_metadata,
    )
    return {
        "ok": ver["ok"],
        "score_bps": ver["score_bps"],
        "error": ver.get("error"),
        "actual_theorems": actual_theorems,
        "preflight_findings_count": 0,
        "findings": [],
        "source_sha256": source_sha256,
        "receipt": receipt if ver["ok"] else None,
        "verification": ver,
    }


def audit_gate_ast_purity_v128() -> dict[str, int]:
    tree = ast.parse(_GATE_V128_SRC)
    counts = {"Import": 0, "Call": 0, "Attribute": 0, "Try": 0, "Loop": 0, "Match": 0, "JoinedStr": 0, "chr36": _GATE_V128_SRC.count(chr(36))}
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
