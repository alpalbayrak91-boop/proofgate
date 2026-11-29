"""ProofGate Core v2.2 (Trilogy-4) Nine Structural Escapes Hardening + Schur-PSD Vendi Gate.

Task ID: KONU-4 / IS-AGUGILO-34052D
Hardens PG-CORE-V22-E1..E9 across lean_gate, ast_gate, slsa_provenance, and sarif_export,
equipped with the KONU-4 Pure-AST zero-call (co_names == ()) 6-ring supermodular gate and
Schur-PSD Hadamard kernel Vendi diversity gate (VS_1, VS_2 >= 3.0). Zero ASCII 36 (KURAL-3).
"""

from __future__ import annotations

import ast
import hashlib
import hmac
import math
import posixpath
import re
import types
import urllib.parse
from dataclasses import dataclass, field
from typing import Any, Iterable, Mapping, Sequence

MAX_ALLOC_ELEMENTS: int = 100_000
MAX_RANGE_ITERS: int = 100_000
MAX_TO_BYTES_LEN: int = 100_000
MAX_AST_NODES: int = 5_000
MAX_AST_DEPTH: int = 80
_STATIC_INT_CAP: int = 10**15

IN_TOTO_STATEMENT_V1: str = "https://in-toto.io/Statement/v1"
SLSA_PROVENANCE_V1: str = "https://slsa.dev/provenance/v1"
DEFAULT_MIN_VS2: float = 3.0
_SENTINEL_NON_CONST = object()


@dataclass(frozen=True)
class GateVerdict:
    """Immutable verification verdict returned by every ProofGate v2.2 gate."""

    accepted: bool
    code: str
    escape_id: str | None = None
    detail: str = ""
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class ScopeFrame:
    """Lexical Lean 4 scope stack frame distinguishing namespace vs section."""

    kind: str  # "namespace" or "section"
    raw_name: str
    ns_parts: tuple[str, ...]


def verify_zero_ascii36(text: str) -> bool:
    """Verify strictly zero occurrences of ASCII codepoint 36 (KURAL-3)."""
    return all(ord(ch) != 36 for ch in text)


# ============================================================================
# Subsystem 1: Hardened Lean Gate (Closes PG-CORE-V22-E1, E2, E3)
# ============================================================================

_LEAN_METAPROG_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("addDecl", re.compile(r"\b(?:Lean\.)?addDecl\b")),
    ("opaqueDecl", re.compile(r"(?:\bDeclaration\.opaqueDecl\b|\.opaqueDecl\b|\bOpaqueVal\b)")),
    (
        "admitGoal",
        re.compile(
            r"(?:\b(?:Lean\.Elab\.)?admitGoal\b|\bMeta\.admit\b|\b(?:Lean\.Meta\.)?mkSorry\b|\bsorryAx\b)"
        ),
    ),
    (
        "Environment.add",
        re.compile(
            r"(?:\b(?:Lean\.)?Environment\.add\b|\benv\.add\b|\b(?:Lean\.)?addAndCompile\b"
            r"|\bmodifyEnv\b|\belabCommand\b|\brun_meta\b)"
        ),
    ),
)

_LEAN_FORBIDDEN_AXIOM_RE: re.Pattern[str] = re.compile(
    r"(?:\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bDeclaration\.axiomDecl\b"
    r"|\bunsafe\b|@\[\s*(?:implemented_by|extern)\b)"
)
_LEAN_NAMESPACE_RE: re.Pattern[str] = re.compile(r"\Anamespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\Z")
_LEAN_SECTION_RE: re.Pattern[str] = re.compile(r"\Asection(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\Z")
_LEAN_END_RE: re.Pattern[str] = re.compile(r"\Aend(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\Z")
_LEAN_PRINT_AXIOMS_RE: re.Pattern[str] = re.compile(r"\A#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)\Z")
_LEAN_PUBLIC_THM_START_RE: re.Pattern[str] = re.compile(
    r"\A(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b(.*)\Z", re.DOTALL
)
_LEAN_PRIVATE_THM_START_RE: re.Pattern[str] = re.compile(
    r"\Aprivate\s+(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b(.*)\Z", re.DOTALL
)
_INT_LITERAL_RE: re.Pattern[str] = re.compile(r"\A-?[0-9]+\Z")


def strip_lean_comments_and_strings(source: str) -> str:
    """Remove Lean 4 line (--) and nested block (/- ... -/) comments, masking string bodies."""
    out: list[str] = []
    n, i, block_depth, in_string = len(source), 0, 0, False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append('"')
            i += 1
        else:
            out.append(ch)
            i += 1
    if block_depth != 0:
        raise ValueError("Unclosed Lean block comment /- ... -/")
    return "".join(out)


def push_scope_frame(stack: list[ScopeFrame], kind: str, name: str) -> None:
    """Push namespace segments or a single section frame (closes PG-CORE-V22-E2)."""
    if kind == "namespace":
        parts = [p for p in name.split(".") if p]
        if not parts:
            raise ValueError("Empty namespace identifier")
        for part in parts:
            stack.append(ScopeFrame(kind="namespace", raw_name=part, ns_parts=(part,)))
    elif kind == "section":
        stack.append(ScopeFrame(kind="section", raw_name=name, ns_parts=()))
    else:
        raise ValueError(f"Unknown scope kind: {kind}")


def pop_scope_frame(stack: list[ScopeFrame], end_name: str) -> tuple[bool, str]:
    """Pop matching scope frame(s) for `end [name]` without cross-kind namespace underflow."""
    if not stack:
        return False, "Scope underflow on 'end' with empty scope stack"
    if end_name == "":
        top = stack[-1]
        if top.kind == "section" and top.raw_name == "":
            stack.pop()
            return True, "popped_anonymous_section"
        return False, f"Anonymous 'end' cannot close {top.kind} '{top.raw_name}'"

    if stack[-1].raw_name == end_name:
        stack.pop()
        return True, f"popped_{end_name}"

    parts = [p for p in end_name.split(".") if p]
    if len(parts) > 1:
        if len(stack) < len(parts):
            return False, f"Scope underflow: 'end {end_name}' exceeds stack depth {len(stack)}"
        for offset, part in enumerate(reversed(parts), start=1):
            frame = stack[-offset]
            if frame.kind != "namespace" or frame.raw_name != part:
                return False, f"Scope mismatch on 'end {end_name}' at '{frame.raw_name}'"
        for _ in parts:
            stack.pop()
        return True, f"popped_dotted_namespace_{end_name}"

    return False, f"Scope mismatch on 'end {end_name}': top is {stack[-1].kind} '{stack[-1].raw_name}'"


def current_fqn_prefix(stack: Sequence[ScopeFrame]) -> str:
    return ".".join(part for frame in stack for part in frame.ns_parts)


def resolve_decl_fqn(stack: Sequence[ScopeFrame], raw_decl_name: str) -> str:
    if raw_decl_name.startswith("_root_."):
        return raw_decl_name[len("_root_.") :]
    prefix = current_fqn_prefix(stack)
    return f"{prefix}.{raw_decl_name}" if prefix else raw_decl_name


def _has_balanced_outer_parens(text: str) -> bool:
    if len(text) < 2 or text[0] != "(" or text[-1] != ")":
        return False
    depth = 0
    for idx, ch in enumerate(text):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and idx < len(text) - 1:
                return False
    return depth == 0


def normalize_lean_expr(expr: str) -> str:
    cur = " ".join(expr.strip().split())
    while _has_balanced_outer_parens(cur):
        cur = " ".join(cur[1:-1].strip().split())
    cur = re.sub(r"\s*!=\s*", " ≠ ", cur)
    cur = re.sub(r"\s*≠\s*", " ≠ ", cur)
    cur = re.sub(r"\s*=\s*", " = ", cur)
    cur = re.sub(r"\s*->\s*", " → ", cur)
    cur = re.sub(r"\s*→\s*", " → ", cur)
    cur = " ".join(cur.split())
    if cur.startswith("Not "):
        cur = f"¬ {normalize_lean_expr(cur[4:])}"
    elif cur.startswith("¬"):
        cur = f"¬ {normalize_lean_expr(cur[1:])}"
    return cur


def _split_top_level(text: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth, start, i, m, n = 0, 0, 0, len(sep), len(text)
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            i += m
            start = i
            continue
        i += 1
    parts.append(text[start:])
    return parts


def _strip_optional_binder_label(premise: str) -> str:
    cur = premise.strip()
    while _has_balanced_outer_parens(cur):
        cur = cur[1:-1].strip()
    colon_parts = _split_top_level(cur, ":")
    if len(colon_parts) >= 2 and re.match(r"\A[A-Za-z_][A-Za-z0-9_'\s]*\Z", colon_parts[0].strip()):
        return ":".join(colon_parts[1:]).strip()
    return cur


def is_vacuous_lean_hypothesis(raw_type: str) -> tuple[bool, str]:
    """Detect compound self-inequality and negated truth vacuity (closes PG-CORE-V22-E1)."""
    t = normalize_lean_expr(_strip_optional_binder_label(raw_type))
    if not t:
        return False, ""
    if t == "False":
        return True, "direct_false_hypothesis"
    if t in {"¬ True", "True → False", "True = False", "False = True", "true = false", "false = true"}:
        return True, f"negated_truth_hypothesis:{t}"
    if t in {"Bool.true = Bool.false", "Bool.false = Bool.true"}:
        return True, f"contradictory_bool_hypothesis:{t}"

    arrow_parts = _split_top_level(t, "→")
    if len(arrow_parts) == 2 and normalize_lean_expr(arrow_parts[1]) == "False":
        antecedent = normalize_lean_expr(arrow_parts[0])
        if antecedent == "True":
            return True, "implication_true_to_false"
        eq_parts = _split_top_level(antecedent, "=")
        if len(eq_parts) == 2:
            lhs, rhs = normalize_lean_expr(eq_parts[0]), normalize_lean_expr(eq_parts[1])
            if lhs and lhs == rhs:
                return True, f"implication_self_eq_to_false:{lhs}"

    if t.startswith("¬ "):
        inner = normalize_lean_expr(t[2:])
        if inner == "True":
            return True, "negated_true"
        eq_parts = _split_top_level(inner, "=")
        if len(eq_parts) == 2:
            lhs, rhs = normalize_lean_expr(eq_parts[0]), normalize_lean_expr(eq_parts[1])
            if lhs and lhs == rhs:
                return True, f"negated_compound_self_equality:{lhs}"

    neq_parts = _split_top_level(t, "≠")
    if len(neq_parts) == 2:
        lhs, rhs = normalize_lean_expr(neq_parts[0]), normalize_lean_expr(neq_parts[1])
        if lhs and lhs == rhs:
            return True, f"compound_self_inequality:{lhs}"

    for strict_op in ("<", ">"):
        ord_parts = _split_top_level(t, strict_op)
        if len(ord_parts) == 2:
            lhs, rhs = normalize_lean_expr(ord_parts[0]), normalize_lean_expr(ord_parts[1])
            if lhs and lhs == rhs:
                return True, f"irreflexive_self_order:{lhs}"

    eq_parts = _split_top_level(t, "=")
    if len(eq_parts) == 2:
        lhs, rhs = normalize_lean_expr(eq_parts[0]), normalize_lean_expr(eq_parts[1])
        if _INT_LITERAL_RE.match(lhs) and _INT_LITERAL_RE.match(rhs) and int(lhs) != int(rhs):
            return True, f"distinct_literal_equality:{lhs}={rhs}"

    return False, ""


def _extract_signature_before_body(decl_tail: str) -> str:
    depth, n, i = 0, len(decl_tail), 0
    while i < n:
        ch = decl_tail[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if decl_tail.startswith(":=", i) or re.match(r"\bwhere\b", decl_tail[i:]):
                return decl_tail[:i]
        i += 1
    return decl_tail


def extract_theorem_hypotheses(signature: str) -> list[str]:
    hyps: list[str] = []
    n, i, depth, top_colon_idx = len(signature), 0, 0, -1
    matching = {"(": ")", "{": "}", "[": "]"}
    while i < n:
        ch = signature[i]
        if ch in matching and depth == 0:
            close_ch, bdepth, j = matching[ch], 1, i + 1
            while j < n and bdepth > 0:
                if signature[j] == ch:
                    bdepth += 1
                elif signature[j] == close_ch:
                    bdepth -= 1
                j += 1
            cparts = _split_top_level(signature[i + 1 : j - 1], ":")
            if len(cparts) >= 2:
                hyps.append(":".join(cparts[1:]).strip())
            i = j
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if i + 1 < n and signature[i + 1] == "=":
                break
            top_colon_idx = i
            break
        i += 1

    if top_colon_idx != -1:
        norm_arrows = re.sub(r"->", "→", signature[top_colon_idx + 1 :].strip())
        for prem in _split_top_level(norm_arrows, "→")[:-1]:
            if prem.strip():
                hyps.append(prem.strip())
    return hyps


def _split_lean_commands(clean_source: str) -> list[str]:
    commands: list[str] = []
    current: list[str] = []
    cmd_starters = (
        "namespace ", "section", "end", "#print ", "theorem ", "lemma ",
        "protected theorem ", "protected lemma ", "private theorem ", "private lemma ",
        "def ", "protected def ", "private def ", "abbrev ", "structure ",
        "inductive ", "class ", "instance ", "set_option ", "open ", "variable ", "universe ",
    )
    for raw_line in clean_source.splitlines():
        stripped = raw_line.strip()
        if not stripped:
            continue
        is_new_top = (raw_line == raw_line.lstrip()) and any(
            stripped == kw.strip() or stripped.startswith(kw) for kw in cmd_starters
        )
        if is_new_top and current:
            commands.append("\n".join(current))
            current = [stripped]
        else:
            current.append(stripped)
    if current:
        commands.append("\n".join(current))
    return commands


def verify_lean_gate(
    lean_source: str,
    *,
    require_print_axioms: bool = True,
    forbid_imports: bool = False,
) -> GateVerdict:
    """Hardened Lean 4 static soundness gate closing E1, E2, and E3."""
    if not verify_zero_ascii36(lean_source):
        return GateVerdict(False, "REJECT_KURAL3_ASCII36", detail="ASCII 36 forbidden by KURAL-3")
    try:
        clean = strip_lean_comments_and_strings(lean_source)
    except ValueError as exc:
        return GateVerdict(False, "REJECT_LEAN_LEX_ERROR", detail=str(exc))

    if forbid_imports and re.search(r"(?m)^\s*import\b", clean):
        return GateVerdict(False, "REJECT_FORBIDDEN_IMPORT", detail="Imports forbidden in Pure-Init mode")

    for label, pattern in _LEAN_METAPROG_PATTERNS:
        m = pattern.search(clean)
        if m is not None:
            return GateVerdict(
                False,
                "REJECT_METAPROG_OPAQUE_OR_ADMITGOAL",
                escape_id="PG-CORE-V22-E3",
                detail=f"Forbidden Lean metaprogramming primitive '{label}' ({m.group(0)})",
                metadata={"matched_primitive": label, "token": m.group(0)},
            )

    m_forb = _LEAN_FORBIDDEN_AXIOM_RE.search(clean)
    if m_forb is not None:
        return GateVerdict(False, "REJECT_FORBIDDEN_AXIOM_OR_SORRY", detail=f"Forbidden token '{m_forb.group(0)}'")

    scope_stack: list[ScopeFrame] = []
    public_theorems: list[str] = []
    declared_set: set[str] = set()
    audited_theorems: set[str] = set()

    for cmd in _split_lean_commands(clean):
        first_line = cmd.splitlines()[0].strip()
        m_ns = _LEAN_NAMESPACE_RE.match(first_line)
        if m_ns:
            push_scope_frame(scope_stack, "namespace", m_ns.group(1))
            continue
        m_sec = _LEAN_SECTION_RE.match(first_line)
        if m_sec:
            push_scope_frame(scope_stack, "section", m_sec.group(1) or "")
            continue
        m_end = _LEAN_END_RE.match(first_line)
        if m_end:
            ok, reason = pop_scope_frame(scope_stack, m_end.group(1) or "")
            if not ok:
                return GateVerdict(False, "REJECT_SCOPE_MISMATCH", escape_id="PG-CORE-V22-E2", detail=reason)
            continue
        m_pa = _LEAN_PRINT_AXIOMS_RE.match(first_line)
        if m_pa:
            raw_target = m_pa.group(1)
            scoped_candidate = resolve_decl_fqn(scope_stack, raw_target)
            if scoped_candidate in declared_set:
                audited_theorems.add(scoped_candidate)
            elif raw_target in declared_set:
                audited_theorems.add(raw_target)
            else:
                return GateVerdict(
                    False,
                    "REJECT_UNKNOWN_PRINT_AXIOMS_TARGET",
                    escape_id="PG-CORE-V22-E2",
                    detail=f"#print axioms references undeclared target '{raw_target}'",
                )
            continue

        m_pub = _LEAN_PUBLIC_THM_START_RE.match(cmd)
        m_priv = _LEAN_PRIVATE_THM_START_RE.match(cmd)
        if m_pub or m_priv:
            match_obj = m_pub if m_pub is not None else m_priv
            assert match_obj is not None
            fqn = resolve_decl_fqn(scope_stack, match_obj.group(1))
            sig = _extract_signature_before_body(match_obj.group(2))
            for hyp in extract_theorem_hypotheses(sig):
                vacuous, vac_reason = is_vacuous_lean_hypothesis(hyp)
                if vacuous:
                    return GateVerdict(
                        False,
                        "REJECT_VACUOUS_HYPOTHESIS",
                        escape_id="PG-CORE-V22-E1",
                        detail=f"Theorem '{fqn}' has vacuous hypothesis '{hyp}' ({vac_reason})",
                        metadata={"theorem": fqn, "hypothesis": hyp, "reason": vac_reason},
                    )
            if fqn in declared_set:
                return GateVerdict(False, "REJECT_DUPLICATE_THEOREM_FQN", escape_id="PG-CORE-V22-E2", detail=fqn)
            declared_set.add(fqn)
            if m_pub is not None:
                public_theorems.append(fqn)

    if scope_stack:
        unclosed = ", ".join(f"{f.kind}:{f.raw_name or '<anon>'}" for f in scope_stack)
        return GateVerdict(False, "REJECT_UNCLOSED_SCOPE", escape_id="PG-CORE-V22-E2", detail=unclosed)

    if require_print_axioms:
        missing = [thm for thm in public_theorems if thm not in audited_theorems]
        if missing:
            return GateVerdict(
                False,
                "REJECT_MISSING_PRINT_AXIOMS",
                escape_id="PG-CORE-V22-E2",
                detail=f"Public theorem(s) missing FQN-matched #print axioms: {missing}",
                metadata={"missing_theorems": missing},
            )

    return GateVerdict(
        True,
        "ACCEPT_LEAN_GATE_V22",
        detail=f"Verified {len(public_theorems)} public theorem(s)",
        metadata={"public_theorems": public_theorems, "audited_count": len(audited_theorems)},
    )


# ============================================================================
# Subsystem 2: Hardened AST Gate (Closes PG-CORE-V22-E4, E5, E6)
# ============================================================================


def _ast_depth_and_count(root: ast.AST) -> tuple[int, int]:
    max_depth, count, stack = 0, 0, [(root, 1)]
    while stack:
        node, depth = stack.pop()
        count += 1
        if depth > max_depth:
            max_depth = depth
        for child in ast.iter_child_nodes(node):
            stack.append((child, depth + 1))
    return max_depth, count


def _eval_const_int(expr: ast.AST, const_env: Mapping[str, int]) -> int | None:
    """Constant-fold integer expressions safely without unbounded exponentiation DoS."""
    if isinstance(expr, ast.Constant):
        if isinstance(expr.value, int) and not isinstance(expr.value, bool):
            return max(-_STATIC_INT_CAP, min(_STATIC_INT_CAP, expr.value))
        return None
    if isinstance(expr, ast.Name):
        return const_env.get(expr.id)
    if isinstance(expr, ast.UnaryOp):
        val = _eval_const_int(expr.operand, const_env)
        if val is None:
            return None
        if isinstance(expr.op, ast.UAdd):
            return val
        if isinstance(expr.op, ast.USub):
            return -val
        if isinstance(expr.op, ast.Invert):
            return ~val
        return None
    if isinstance(expr, ast.BinOp):
        left, right = _eval_const_int(expr.left, const_env), _eval_const_int(expr.right, const_env)
        if left is None or right is None:
            return None
        if isinstance(expr.op, ast.Add):
            res = left + right
        elif isinstance(expr.op, ast.Sub):
            res = left - right
        elif isinstance(expr.op, ast.Mult):
            res = left * right
        elif isinstance(expr.op, ast.FloorDiv):
            if right == 0:
                return None
            res = left // right
        elif isinstance(expr.op, ast.Mod):
            if right == 0:
                return None
            res = left % right
        elif isinstance(expr.op, ast.Pow):
            if right < 0:
                return None
            if right > 60 or (abs(left) > 1 and right * math.log2(max(2, abs(left))) > 50):
                return _STATIC_INT_CAP
            res = left**right
        elif isinstance(expr.op, ast.LShift):
            if right < 0:
                return None
            if right > 50:
                return _STATIC_INT_CAP if left > 0 else (-_STATIC_INT_CAP if left < 0 else 0)
            res = left << right
        elif isinstance(expr.op, ast.RShift):
            if right < 0:
                return None
            res = left >> min(right, 64)
        elif isinstance(expr.op, ast.BitOr):
            res = left | right
        elif isinstance(expr.op, ast.BitAnd):
            res = left & right
        elif isinstance(expr.op, ast.BitXor):
            res = left ^ right
        else:
            return None
        return max(-_STATIC_INT_CAP, min(_STATIC_INT_CAP, res))
    return None


def _eval_range_len(call: ast.Call, const_env: Mapping[str, int]) -> int | None:
    if not (isinstance(call.func, ast.Name) and call.func.id == "range" and not call.keywords):
        return None
    if len(call.args) == 1:
        stop = _eval_const_int(call.args[0], const_env)
        return max(0, stop) if stop is not None else None
    if len(call.args) == 2:
        start, stop = _eval_const_int(call.args[0], const_env), _eval_const_int(call.args[1], const_env)
        return max(0, stop - start) if (start is not None and stop is not None) else None
    if len(call.args) == 3:
        start = _eval_const_int(call.args[0], const_env)
        stop = _eval_const_int(call.args[1], const_env)
        step = _eval_const_int(call.args[2], const_env)
        if start is None or stop is None or step is None or step == 0:
            return None
        return max(0, (stop - start + step - 1) // step) if step > 0 else max(0, (start - stop - step - 1) // (-step))
    return None


def _extract_to_bytes_len(call: ast.Call, const_env: Mapping[str, int]) -> int | None:
    func = call.func
    if not (isinstance(func, ast.Attribute) and func.attr == "to_bytes"):
        return None
    for kw in call.keywords:
        if kw.arg == "length":
            return _eval_const_int(kw.value, const_env)
    if isinstance(func.value, ast.Name) and func.value.id == "int":
        return _eval_const_int(call.args[1], const_env) if len(call.args) >= 2 else None
    return _eval_const_int(call.args[0], const_env) if len(call.args) >= 1 else None


def _iter_bound_len(
    iter_expr: ast.AST, const_env: Mapping[str, int], seq_env: Mapping[str, int] | None = None
) -> int | None:
    if isinstance(iter_expr, ast.Call):
        rlen = _eval_range_len(iter_expr, const_env)
        if rlen is not None:
            return rlen
    return _seq_alloc_len(iter_expr, const_env, seq_env)


def _seq_alloc_len(
    expr: ast.AST,
    const_env: Mapping[str, int],
    seq_env: Mapping[str, int] | None = None,
) -> int | None:
    """Recursive sequence allocation length envelope (closes PG-CORE-V22-E5)."""
    if isinstance(expr, ast.Name):
        return seq_env.get(expr.id) if seq_env is not None else None
    if isinstance(expr, ast.Constant):
        return len(expr.value) if isinstance(expr.value, (str, bytes)) else None
    if isinstance(expr, (ast.List, ast.Tuple, ast.Set)):
        total = 0
        for elt in expr.elts:
            if isinstance(elt, ast.Starred):
                sub = _seq_alloc_len(elt.value, const_env, seq_env)
                total += sub if sub is not None else 1
            else:
                total += 1
        return total
    if isinstance(expr, ast.Dict):
        return len(expr.keys)
    if isinstance(expr, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
        prod = 1
        for gen in expr.generators:
            glen = _iter_bound_len(gen.iter, const_env, seq_env)
            if glen is None:
                return None
            prod = min(_STATIC_INT_CAP, prod * glen)
        return prod
    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, ast.Mult):
            l_seq, r_int = _seq_alloc_len(expr.left, const_env, seq_env), _eval_const_int(expr.right, const_env)
            if l_seq is not None and r_int is not None:
                return min(_STATIC_INT_CAP, l_seq * max(0, r_int))
            r_seq, l_int = _seq_alloc_len(expr.right, const_env, seq_env), _eval_const_int(expr.left, const_env)
            if r_seq is not None and l_int is not None:
                return min(_STATIC_INT_CAP, r_seq * max(0, l_int))
            return None
        if isinstance(expr.op, ast.Add):
            l_seq, r_seq = _seq_alloc_len(expr.left, const_env, seq_env), _seq_alloc_len(expr.right, const_env, seq_env)
            if l_seq is not None and r_seq is not None:
                return min(_STATIC_INT_CAP, l_seq + r_seq)
            return None
    if isinstance(expr, ast.Call):
        tb_len = _extract_to_bytes_len(expr, const_env)
        if tb_len is not None:
            return max(0, tb_len)
        if isinstance(expr.func, ast.Name) and not expr.keywords and len(expr.args) == 1:
            if expr.func.id in {"bytes", "bytearray"}:
                n_int = _eval_const_int(expr.args[0], const_env)
                return n_int if (n_int is not None and n_int >= 0) else None
            if expr.func.id in {"list", "tuple", "set", "frozenset"}:
                return _iter_bound_len(expr.args[0], const_env, seq_env)
    return None


def _collect_all_param_names(
    fn_node: ast.FunctionDef | ast.AsyncFunctionDef, *, is_method: bool = False
) -> list[str]:
    args_obj = fn_node.args
    pos = [a.arg for a in args_obj.posonlyargs] + [a.arg for a in args_obj.args]
    if is_method and pos and pos[0] in {"self", "cls"}:
        pos = pos[1:]
    names = list(pos)
    if args_obj.vararg is not None:
        names.append(args_obj.vararg.arg)
    names.extend(a.arg for a in args_obj.kwonlyargs)
    if args_obj.kwarg is not None:
        names.append(args_obj.kwarg.arg)
    return names


def _eval_general_const(expr: ast.AST, env: Mapping[str, Any]) -> Any:
    if isinstance(expr, ast.Constant):
        return expr.value
    if isinstance(expr, ast.Name):
        return env.get(expr.id, _SENTINEL_NON_CONST)
    if isinstance(expr, (ast.Tuple, ast.List)):
        items = [_eval_general_const(e, env) for e in expr.elts]
        if any(v is _SENTINEL_NON_CONST for v in items):
            return _SENTINEL_NON_CONST
        return tuple(items) if isinstance(expr, ast.Tuple) else items
    if isinstance(expr, ast.Subscript):
        c, idx = _eval_general_const(expr.value, env), _eval_general_const(expr.slice, env)
        if c is not _SENTINEL_NON_CONST and isinstance(idx, int) and isinstance(c, (tuple, list, str, bytes)):
            if -len(c) <= idx < len(c):
                return c[idx]
        return _SENTINEL_NON_CONST
    int_env = {k: v for k, v in env.items() if isinstance(v, int) and not isinstance(v, bool)}
    ival = _eval_const_int(expr, int_env)
    return ival if ival is not None else _SENTINEL_NON_CONST


def _bind_target_constants(target: ast.AST, val: Any, env: dict[str, Any]) -> None:
    if isinstance(target, ast.Name):
        if val is _SENTINEL_NON_CONST:
            env.pop(target.id, None)
        else:
            env[target.id] = val
    elif isinstance(target, (ast.Tuple, ast.List)):
        has_star = any(isinstance(e, ast.Starred) for e in target.elts)
        if not has_star and isinstance(val, (tuple, list)) and len(val) == len(target.elts):
            for sub_t, sub_v in zip(target.elts, val):
                _bind_target_constants(sub_t, sub_v, env)
        else:
            for sub_t in target.elts:
                _bind_target_constants(
                    sub_t.value if isinstance(sub_t, ast.Starred) else sub_t, _SENTINEL_NON_CONST, env
                )


def _iter_non_nested_nodes(stmts: Sequence[ast.stmt]) -> Iterable[ast.AST]:
    stack: list[ast.AST] = list(reversed(stmts))
    while stack:
        node = stack.pop()
        yield node
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for ch in reversed(list(ast.iter_child_nodes(node))):
                stack.append(ch)


def _is_dead_param_constant_oracle(
    fn_node: ast.FunctionDef | ast.AsyncFunctionDef,
    outer_const_env: Mapping[str, int] | None = None,
    *,
    is_method: bool = False,
) -> bool:
    """Detect dead-parameter constant-spoofing oracles including tuple unpacking & posonly/kwonly (E6a)."""
    params = _collect_all_param_names(fn_node, is_method=is_method)
    if not params:
        return False
    param_set = set(params)
    loaded_params: set[str] = set()
    has_yield_or_raise = False
    return_nodes: list[ast.Return] = []

    for node in _iter_non_nested_nodes(fn_node.body):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id in param_set:
            loaded_params.add(node.id)
        elif isinstance(node, (ast.Yield, ast.YieldFrom, ast.Raise)):
            has_yield_or_raise = True
        elif isinstance(node, ast.Return):
            return_nodes.append(node)

    if not loaded_params and not has_yield_or_raise:
        return True
    if not return_nodes or has_yield_or_raise:
        return False

    env: dict[str, Any] = {k: v for k, v in (outer_const_env or {}).items() if k not in param_set}
    for stmt in fn_node.body:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            continue
        if isinstance(stmt, ast.Assign):
            val = _eval_general_const(stmt.value, env)
            for tgt in stmt.targets:
                _bind_target_constants(tgt, val, env)
        elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
            _bind_target_constants(stmt.target, _eval_general_const(stmt.value, env), env)
        elif isinstance(stmt, ast.Return):
            if stmt.value is not None and _eval_general_const(stmt.value, env) is _SENTINEL_NON_CONST:
                return False
        else:
            for sub in _iter_non_nested_nodes([stmt]):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                    env.pop(sub.id, None)
                elif isinstance(sub, ast.Return) and sub.value is not None:
                    if _eval_general_const(sub.value, env) is _SENTINEL_NON_CONST:
                        return False
    return True


def _collect_scope_store_counts(stmts: Sequence[ast.stmt]) -> dict[str, int]:
    counts: dict[str, int] = {}

    def _walk_target(tgt: ast.AST, amt: int = 1) -> None:
        if isinstance(tgt, ast.Name):
            counts[tgt.id] = counts.get(tgt.id, 0) + amt
        elif isinstance(tgt, (ast.Tuple, ast.List)):
            for elt in tgt.elts:
                _walk_target(elt, amt)
        elif isinstance(tgt, ast.Starred):
            _walk_target(tgt.value, amt)

    for node in _iter_non_nested_nodes(stmts):
        if isinstance(node, ast.Assign):
            for t in node.targets:
                _walk_target(t, 1)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            _walk_target(node.target, 1)
        elif isinstance(node, (ast.AugAssign, ast.NamedExpr, ast.For, ast.AsyncFor, ast.comprehension)):
            _walk_target(node.target, 2)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            for nm in node.names:
                counts[nm] = counts.get(nm, 0) + 2
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            counts[node.name] = counts.get(node.name, 0) + 2
    return counts


def _bind_int_and_seq_targets(
    target: ast.AST,
    value_expr: ast.AST,
    const_env: dict[str, int],
    seq_env: dict[str, int],
    *,
    allow_bind: Mapping[str, bool],
) -> None:
    if isinstance(target, ast.Name):
        name = target.id
        ival = _eval_const_int(value_expr, const_env)
        slen = _seq_alloc_len(value_expr, const_env, seq_env)
        if not allow_bind.get(name, True):
            if ival is not None:
                prev = const_env.get(name)
                const_env[name] = ival if prev is None else max(prev, ival, key=abs)
            if slen is not None:
                seq_env[name] = max(seq_env.get(name, 0), slen)
            return
        if ival is not None:
            const_env[name] = ival
        else:
            const_env.pop(name, None)
        if slen is not None:
            seq_env[name] = slen
        else:
            seq_env.pop(name, None)
    elif isinstance(target, (ast.Tuple, ast.List)) and isinstance(value_expr, (ast.Tuple, ast.List)):
        if len(target.elts) == len(value_expr.elts) and not any(isinstance(e, ast.Starred) for e in target.elts):
            for sub_t, sub_v in zip(target.elts, value_expr.elts):
                _bind_int_and_seq_targets(sub_t, sub_v, const_env, seq_env, allow_bind=allow_bind)


def _check_expr_bounds(
    root_expr: ast.AST,
    const_env: Mapping[str, int],
    seq_env: Mapping[str, int],
    *,
    in_function_scope: bool,
) -> GateVerdict | None:
    uses_local_const = any(isinstance(s, ast.Name) and s.id in const_env for s in ast.walk(root_expr))

    for sub in ast.walk(root_expr):
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and sub.func.attr == "to_bytes":
            tb_len = _extract_to_bytes_len(sub, const_env)
            if tb_len is not None and (tb_len < 0 or tb_len > MAX_TO_BYTES_LEN):
                return GateVerdict(
                    False,
                    "REJECT_AST_TO_BYTES_BOMB",
                    escape_id="PG-CORE-V22-E6",
                    detail=f"int.to_bytes length {tb_len} exceeds {MAX_TO_BYTES_LEN}",
                    metadata={"to_bytes_length": tb_len, "limit": MAX_TO_BYTES_LEN},
                )

    for sub in ast.walk(root_expr):
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "range":
            if len(sub.args) == 3 and _eval_const_int(sub.args[2], const_env) == 0:
                return GateVerdict(False, "REJECT_AST_ZERO_RANGE_STEP", escape_id="PG-CORE-V22-E4")
            rlen = _eval_range_len(sub, const_env)
            if rlen is not None and rlen > MAX_RANGE_ITERS:
                esc = "PG-CORE-V22-E4" if (in_function_scope and uses_local_const) else "PG-CORE-V22-E5"
                return GateVerdict(
                    False,
                    "REJECT_AST_RANGE_BOMB",
                    escape_id=esc,
                    detail=f"range() bound {rlen} exceeds {MAX_RANGE_ITERS}",
                    metadata={"range_len": rlen, "limit": MAX_RANGE_ITERS},
                )

    for sub in ast.walk(root_expr):
        slen = _seq_alloc_len(sub, const_env, seq_env)
        if slen is not None and slen > MAX_ALLOC_ELEMENTS:
            is_chained_or_comp = isinstance(
                sub, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)
            ) or (
                isinstance(sub, ast.BinOp)
                and isinstance(sub.op, (ast.Mult, ast.Add))
                and (
                    isinstance(sub.left, (ast.BinOp, ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.Name))
                    or isinstance(sub.right, (ast.BinOp, ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.Name))
                )
            )
            simple_local_mult = (
                isinstance(sub, ast.BinOp)
                and isinstance(sub.right, ast.Name)
                and isinstance(sub.left, (ast.List, ast.Tuple))
                and in_function_scope
            )
            esc = "PG-CORE-V22-E5" if (is_chained_or_comp and not simple_local_mult) else (
                "PG-CORE-V22-E4" if (in_function_scope and uses_local_const) else "PG-CORE-V22-E5"
            )
            return GateVerdict(
                False,
                "REJECT_AST_SEQ_ALLOC_BOMB",
                escape_id=esc,
                detail=f"Sequence allocation bound {slen} exceeds {MAX_ALLOC_ELEMENTS}",
                metadata={"alloc_len": slen, "limit": MAX_ALLOC_ELEMENTS},
            )
    return None


def _audit_stmt_block(
    stmts: Sequence[ast.stmt],
    parent_const_env: Mapping[str, int],
    parent_seq_env: Mapping[str, int],
    *,
    in_function_scope: bool,
    in_class_scope: bool,
) -> GateVerdict | None:
    store_counts = _collect_scope_store_counts(stmts)
    const_env = {k: v for k, v in parent_const_env.items() if k not in store_counts}
    seq_env = {k: v for k, v in parent_seq_env.items() if k not in store_counts}
    allow_single = {name: (cnt == 1) for name, cnt in store_counts.items()}

    def _walk(block: Sequence[ast.stmt]) -> GateVerdict | None:
        for stmt in block:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in stmt.decorator_list:
                    v = _check_expr_bounds(dec, const_env, seq_env, in_function_scope=in_function_scope)
                    if v is not None:
                        return v
                for dflt in list(stmt.args.defaults) + [d for d in stmt.args.kw_defaults if d is not None]:
                    v = _check_expr_bounds(dflt, const_env, seq_env, in_function_scope=in_function_scope)
                    if v is not None:
                        return v
                if _is_dead_param_constant_oracle(stmt, const_env, is_method=in_class_scope):
                    return GateVerdict(
                        False,
                        "REJECT_DEAD_PARAM_CONSTANT_ORACLE",
                        escape_id="PG-CORE-V22-E6",
                        detail=f"Function '{stmt.name}' ignores parameters and returns constant oracle value",
                        metadata={"function": stmt.name},
                    )
                params = set(_collect_all_param_names(stmt, is_method=False))
                fn_const = {k: v for k, v in const_env.items() if k not in params}
                fn_seq = {k: v for k, v in seq_env.items() if k not in params}
                v = _audit_stmt_block(stmt.body, fn_const, fn_seq, in_function_scope=True, in_class_scope=False)
                if v is not None:
                    return v
            elif isinstance(stmt, ast.ClassDef):
                for base in list(stmt.bases) + [kw.value for kw in stmt.keywords]:
                    v = _check_expr_bounds(base, const_env, seq_env, in_function_scope=in_function_scope)
                    if v is not None:
                        return v
                v = _audit_stmt_block(
                    stmt.body, const_env, seq_env, in_function_scope=in_function_scope, in_class_scope=True
                )
                if v is not None:
                    return v
            elif isinstance(stmt, ast.Assign):
                v = _check_expr_bounds(stmt.value, const_env, seq_env, in_function_scope=in_function_scope)
                if v is not None:
                    return v
                for tgt in stmt.targets:
                    _bind_int_and_seq_targets(tgt, stmt.value, const_env, seq_env, allow_bind=allow_single)
            elif isinstance(stmt, ast.AnnAssign):
                if stmt.value is not None:
                    v = _check_expr_bounds(stmt.value, const_env, seq_env, in_function_scope=in_function_scope)
                    if v is not None:
                        return v
                    _bind_int_and_seq_targets(stmt.target, stmt.value, const_env, seq_env, allow_bind=allow_single)
            elif isinstance(stmt, ast.AugAssign):
                v = _check_expr_bounds(stmt.value, const_env, seq_env, in_function_scope=in_function_scope)
                if v is not None:
                    return v
            elif isinstance(stmt, (ast.For, ast.AsyncFor)):
                v = _check_expr_bounds(stmt.iter, const_env, seq_env, in_function_scope=in_function_scope)
                if v is not None:
                    return v
                for sb in (stmt.body, stmt.orelse):
                    v = _walk(sb)
                    if v is not None:
                        return v
            elif isinstance(stmt, (ast.While, ast.If)):
                v = _check_expr_bounds(stmt.test, const_env, seq_env, in_function_scope=in_function_scope)
                if v is not None:
                    return v
                for sb in (stmt.body, stmt.orelse):
                    v = _walk(sb)
                    if v is not None:
                        return v
            elif isinstance(stmt, (ast.With, ast.AsyncWith)):
                for item in stmt.items:
                    v = _check_expr_bounds(item.context_expr, const_env, seq_env, in_function_scope=in_function_scope)
                    if v is not None:
                        return v
                v = _walk(stmt.body)
                if v is not None:
                    return v
            elif isinstance(stmt, ast.Try):
                for sb in (stmt.body, stmt.orelse, stmt.finalbody, *[h.body for h in stmt.handlers]):
                    v = _walk(sb)
                    if v is not None:
                        return v
            else:
                for child in ast.iter_child_nodes(stmt):
                    if isinstance(child, ast.expr):
                        v = _check_expr_bounds(child, const_env, seq_env, in_function_scope=in_function_scope)
                        if v is not None:
                            return v
        return None

    return _walk(stmts)


_FORBIDDEN_PYTHON_CALLS: frozenset[str] = frozenset(
    {"eval", "exec", "compile", "open", "__import__", "getattr", "setattr", "delattr", "globals", "locals", "vars", "breakpoint", "input"}
)


def verify_ast_gate(python_source: str) -> GateVerdict:
    """Hardened Python AST static safety & non-vacuity gate closing E4, E5, and E6."""
    if not verify_zero_ascii36(python_source):
        return GateVerdict(False, "REJECT_KURAL3_ASCII36", detail="ASCII 36 forbidden by KURAL-3")
    if "\x00" in python_source:
        return GateVerdict(False, "REJECT_AST_NULL_BYTE", detail="NUL byte forbidden")
    try:
        tree = ast.parse(python_source, mode="exec")
    except SyntaxError as exc:
        return GateVerdict(False, "REJECT_AST_SYNTAX_ERROR", detail=f"SyntaxError: {exc.msg}")

    depth, count = _ast_depth_and_count(tree)
    if depth > MAX_AST_DEPTH or count > MAX_AST_NODES:
        return GateVerdict(False, "REJECT_AST_COMPLEXITY_BOUND", detail=f"depth={depth}, count={count}")

    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            return GateVerdict(False, "REJECT_AST_FORBIDDEN_IMPORT", detail="Imports forbidden")
        if isinstance(node, ast.Name) and node.id.startswith("__") and node.id.endswith("__"):
            return GateVerdict(False, "REJECT_AST_DUNDER_NAME", detail=node.id)
        if isinstance(node, ast.Attribute) and node.attr.startswith("__") and node.attr.endswith("__"):
            return GateVerdict(False, "REJECT_AST_DUNDER_ATTR", detail=node.attr)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in _FORBIDDEN_PYTHON_CALLS:
            return GateVerdict(False, "REJECT_AST_FORBIDDEN_BUILTIN", detail=node.func.id)

    verdict = _audit_stmt_block(tree.body, {}, {}, in_function_scope=False, in_class_scope=False)
    if verdict is not None:
        return verdict
    return GateVerdict(True, "ACCEPT_AST_GATE_V22", detail="AST gate checks passed", metadata={"ast_depth": depth, "ast_nodes": count})


# ============================================================================
# KONU-4 Pure-AST Zero-Call (`co_names == ()`) 6-Ring Supermodular Gate
# ============================================================================


def eval_six_ring_supermodular_kernel(
    r1: int, r2: int, r3: int, r4: int, r5: int, r6: int
) -> tuple[bool, int, int]:
    """Pure-AST zero-call 6-ring supermodular evaluator (`__code__.co_names == ()`).

    Phi(r) = (2*r1 + 3*r2 + 4*r3 + 5*r4 + 4*r5 + 3*r6) + sum_{i<j} r_i*r_j + 6*(r1*r2*r3*r4*r5*r6).
    Strictly supermodular on {0,1}^6; Phi(1,1,1,1,1,1) == 42; any failure => Phi(r) <= 29 (gap = 13).
    """
    b1 = 1 if r1 else 0
    b2 = 1 if r2 else 0
    b3 = 1 if r3 else 0
    b4 = 1 if r4 else 0
    b5 = 1 if r5 else 0
    b6 = 1 if r6 else 0
    linear = 2 * b1 + 3 * b2 + 4 * b3 + 5 * b4 + 4 * b5 + 3 * b6
    pairwise = (
        b1 * (b2 + b3 + b4 + b5 + b6)
        + b2 * (b3 + b4 + b5 + b6)
        + b3 * (b4 + b5 + b6)
        + b4 * (b5 + b6)
        + b5 * b6
    )
    conjunction = b1 * b2 * b3 * b4 * b5 * b6
    phi = linear + pairwise + 6 * conjunction
    return (phi == 42, phi, b1 + b2 + b3 + b4 + b5 + b6)


def _iter_nested_function_code_objects(module_code: types.CodeType) -> list[types.CodeType]:
    found: list[types.CodeType] = []
    stack = [c for c in module_code.co_consts if isinstance(c, types.CodeType)]
    while stack:
        co = stack.pop()
        found.append(co)
        stack.extend(sub for sub in co.co_consts if isinstance(sub, types.CodeType))
    return found


def verify_pure_ast_six_ring_gate(python_source: str) -> GateVerdict:
    """KONU-4 6-Ring Supermodular Pure-AST Zero-Call (`co_names == ()`) Gate."""
    tree: ast.Module | None = None
    if verify_zero_ascii36(python_source) and "\x00" not in python_source:
        try:
            parsed = ast.parse(python_source, mode="exec")
            depth, count = _ast_depth_and_count(parsed)
            if depth <= MAX_AST_DEPTH and count <= MAX_AST_NODES:
                tree = parsed
        except SyntaxError:
            tree = None

    if tree is None:
        acc, phi, act = eval_six_ring_supermodular_kernel(0, 0, 0, 0, 0, 0)
        return GateVerdict(acc, "REJECT_PURE_AST_RING1_SYNTAX", metadata={"rings": (0, 0, 0, 0, 0, 0), "phi": phi, "active_rings": act})

    has_import_or_dunder, has_call_or_attr = False, False
    fn_defs: list[ast.FunctionDef | ast.AsyncFunctionDef] = []
    for node in ast.walk(tree):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            has_import_or_dunder = True
        elif isinstance(node, ast.Name) and node.id.startswith("__") and node.id.endswith("__"):
            has_import_or_dunder = True
        elif isinstance(node, ast.Attribute):
            has_call_or_attr = True
            if node.attr.startswith("__") and node.attr.endswith("__"):
                has_import_or_dunder = True
        elif isinstance(node, ast.Call):
            has_call_or_attr = True
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            fn_defs.append(node)

    r1, r2, r3 = 1, (0 if has_import_or_dunder else 1), (0 if has_call_or_attr else 1)
    r4 = 0
    non_empty_co_names: dict[str, tuple[str, ...]] = {}
    try:
        mod_code = compile(tree, "<pure_ast_6ring>", "exec")
        fn_codes = _iter_nested_function_code_objects(mod_code)
        for co in (fn_codes if fn_codes else [mod_code]):
            if co.co_names != ():
                non_empty_co_names[co.co_name] = co.co_names
        r4 = 1 if not non_empty_co_names else 0
    except SyntaxError:
        r4 = 0

    alloc_verdict = _audit_stmt_block(tree.body, {}, {}, in_function_scope=False, in_class_scope=False)
    r5 = 1 if (alloc_verdict is None or alloc_verdict.code == "REJECT_DEAD_PARAM_CONSTANT_ORACLE") else 0
    r6 = 0 if any(_is_dead_param_constant_oracle(fn) for fn in fn_defs) else 1

    accepted, phi, active = eval_six_ring_supermodular_kernel(r1, r2, r3, r4, r5, r6)
    rings = (r1, r2, r3, r4, r5, r6)
    return GateVerdict(
        accepted,
        "ACCEPT_PURE_AST_6RING" if accepted else "REJECT_PURE_AST_6RING",
        escape_id=alloc_verdict.escape_id if (not accepted and alloc_verdict is not None) else None,
        detail=f"Phi={phi}/42, rings={rings}",
        metadata={"rings": rings, "phi": phi, "active_rings": active, "non_empty_co_names": non_empty_co_names},
    )


# ============================================================================
# Subsystem 3: Hardened SLSA v1.0 Provenance Gate (Closes PG-CORE-V22-E7, E8)
# ============================================================================

_HEX_SHA256_RE: re.Pattern[str] = re.compile(r"\A[0-9a-fA-F]{64}\Z")
_HEX_SHA512_RE: re.Pattern[str] = re.compile(r"\A[0-9a-fA-F]{128}\Z")
_WIN_DRIVE_PREFIX_RE: re.Pattern[str] = re.compile(r"\A[a-zA-Z]:")


def canonicalize_slsa_subject_name(raw_name: str) -> tuple[bool, str, str]:
    """Canonicalize SLSA subject name while rejecting parent-directory `..` and root escapes (E7)."""
    if not isinstance(raw_name, str) or not raw_name.strip():
        return False, "", "Empty or non-string SLSA subject name"
    if any(ord(c) < 32 or ord(c) == 127 for c in raw_name):
        return False, "", "Control or NUL character in SLSA subject name"

    unquoted = urllib.parse.unquote(raw_name)
    for candidate in (raw_name, unquoted):
        norm_sep = candidate.replace("\\", "/")
        if norm_sep.startswith("/") or _WIN_DRIVE_PREFIX_RE.match(norm_sep):
            return False, "", f"Absolute or drive-prefixed subject forbidden: '{raw_name}'"
        if any(seg == ".." for seg in norm_sep.split("/")):
            return False, "", f"Parent-directory traversal '..' forbidden in subject: '{raw_name}'"

    cleaned = [seg for seg in raw_name.replace("\\", "/").split("/") if seg and seg != "."]
    if not cleaned:
        return False, "", f"Degenerate dot-only subject name forbidden: '{raw_name}'"
    canonical = "/".join(cleaned)
    return True, canonical, "ok"


def verify_slsa_provenance(
    statement: Mapping[str, Any],
    expected_subjects: Mapping[str, str] | None,
    *,
    trusted_builder_ids: set[str] | frozenset[str] | None = None,
) -> GateVerdict:
    """Verify in-toto v1 / SLSA v1.0 provenance statement closing E7 and E8."""
    if expected_subjects is None or not isinstance(expected_subjects, Mapping) or len(expected_subjects) == 0:
        return GateVerdict(
            False,
            "REJECT_SLSA_EMPTY_EXPECTED_SUBJECTS",
            escape_id="PG-CORE-V22-E8",
            detail="expected_subjects must be a non-empty mapping",
        )
    if not isinstance(statement, Mapping):
        return GateVerdict(False, "REJECT_SLSA_INVALID_STATEMENT", detail="Statement must be a mapping")
    if statement.get("_type") != IN_TOTO_STATEMENT_V1:
        return GateVerdict(False, "REJECT_SLSA_STATEMENT_TYPE", detail="Invalid in-toto Statement _type")
    if statement.get("predicateType") != SLSA_PROVENANCE_V1:
        return GateVerdict(False, "REJECT_SLSA_PREDICATE_TYPE", detail="Invalid SLSA predicateType")

    predicate = statement.get("predicate")
    if not isinstance(predicate, Mapping):
        return GateVerdict(False, "REJECT_SLSA_MISSING_PREDICATE", detail="Missing predicate")
    build_def, run_details = predicate.get("buildDefinition"), predicate.get("runDetails")
    if not isinstance(build_def, Mapping) or not isinstance(build_def.get("buildType"), str) or not build_def["buildType"].strip():
        return GateVerdict(False, "REJECT_SLSA_BUILD_DEFINITION", detail="Missing buildDefinition.buildType")
    if not isinstance(run_details, Mapping) or not isinstance(run_details.get("builder"), Mapping):
        return GateVerdict(False, "REJECT_SLSA_RUN_DETAILS", detail="Missing runDetails.builder")
    builder_id = run_details["builder"].get("id")
    if not isinstance(builder_id, str) or not builder_id.strip():
        return GateVerdict(False, "REJECT_SLSA_BUILDER_ID", detail="Missing builder.id")
    if trusted_builder_ids is not None and builder_id not in trusted_builder_ids:
        return GateVerdict(False, "REJECT_SLSA_UNTRUSTED_BUILDER", detail=builder_id)

    raw_subjects_list = statement.get("subject")
    if not isinstance(raw_subjects_list, Sequence) or isinstance(raw_subjects_list, (str, bytes)) or len(raw_subjects_list) == 0:
        return GateVerdict(False, "REJECT_SLSA_EMPTY_SUBJECT_ARRAY", detail="Empty subject list")

    canonical_subjects: dict[str, dict[str, str]] = {}
    raw_subject_names: list[str] = []
    for entry in raw_subjects_list:
        if not isinstance(entry, Mapping):
            return GateVerdict(False, "REJECT_SLSA_INVALID_SUBJECT_ENTRY")
        raw_name = entry.get("name")
        ok, canon_name, err_detail = canonicalize_slsa_subject_name(raw_name)
        if not ok:
            return GateVerdict(
                False,
                "REJECT_SLSA_PATH_TRAVERSAL_SUBJECT",
                escape_id="PG-CORE-V22-E7",
                detail=err_detail,
                metadata={"raw_subject_name": raw_name},
            )
        raw_subject_names.append(str(raw_name))
        digest_obj = entry.get("digest")
        if not isinstance(digest_obj, Mapping) or "sha256" not in digest_obj:
            return GateVerdict(False, "REJECT_SLSA_MISSING_SHA256", detail=canon_name)
        sha256_val = digest_obj.get("sha256")
        if not isinstance(sha256_val, str) or not _HEX_SHA256_RE.match(sha256_val):
            return GateVerdict(False, "REJECT_SLSA_MALFORMED_SHA256", detail=canon_name)
        norm_digests = {"sha256": sha256_val.lower()}
        if "sha512" in digest_obj:
            sha512_val = digest_obj["sha512"]
            if not isinstance(sha512_val, str) or not _HEX_SHA512_RE.match(sha512_val):
                return GateVerdict(False, "REJECT_SLSA_MALFORMED_SHA512", detail=canon_name)
            norm_digests["sha512"] = sha512_val.lower()

        if canon_name in canonical_subjects:
            if not hmac.compare_digest(canonical_subjects[canon_name]["sha256"], norm_digests["sha256"]):
                return GateVerdict(
                    False,
                    "REJECT_SLSA_CONFLICTING_DUPLICATE_SUBJECT",
                    escape_id="PG-CORE-V22-E7",
                    detail=canon_name,
                )
        else:
            canonical_subjects[canon_name] = norm_digests

    verified_expected: dict[str, str] = {}
    for exp_raw_name, exp_digest in expected_subjects.items():
        ok, exp_canon, err_detail = canonicalize_slsa_subject_name(exp_raw_name)
        if not ok:
            return GateVerdict(False, "REJECT_SLSA_PATH_TRAVERSAL_SUBJECT", escape_id="PG-CORE-V22-E7", detail=err_detail)
        if not isinstance(exp_digest, str) or not _HEX_SHA256_RE.match(exp_digest):
            return GateVerdict(False, "REJECT_SLSA_MALFORMED_EXPECTED_SHA256", detail=exp_canon)
        actual_entry = canonical_subjects.get(exp_canon)
        if actual_entry is None:
            return GateVerdict(False, "REJECT_SLSA_MISSING_EXPECTED_SUBJECT", detail=exp_canon)
        if not hmac.compare_digest(actual_entry["sha256"], exp_digest.lower()):
            return GateVerdict(False, "REJECT_SLSA_DIGEST_MISMATCH", detail=exp_canon)
        verified_expected[exp_canon] = exp_digest.lower()

    return GateVerdict(
        True,
        "ACCEPT_SLSA_PROVENANCE_V22",
        detail=f"Verified {len(verified_expected)} expected subject(s)",
        metadata={
            "subject_count": len(canonical_subjects),
            "canonical_subjects": canonical_subjects,
            "raw_subject_names": tuple(raw_subject_names),
            "verified_expected_count": len(verified_expected),
            "builder_id": builder_id,
        },
    )


# ============================================================================
# Subsystem 4: Hardened SARIF v2.1.0 URI Gate (Closes PG-CORE-V22-E9)
# ============================================================================

_WINDOWS_DRIVE_RE: re.Pattern[str] = re.compile(r"\A[a-zA-Z]:[/\\]")
_URI_SCHEME_RE: re.Pattern[str] = re.compile(r"\A([a-zA-Z][a-zA-Z0-9+.-]*):")


def peel_rfc3986_schemes(raw_uri: str) -> tuple[tuple[str, ...], str, bool]:
    """Peel RFC 3986 URI schemes (`^[a-zA-Z][a-zA-Z0-9+.-]*:`), preserving Windows drive `^[a-zA-Z]:[/\\]`."""
    schemes: list[str] = []
    rest = raw_uri
    while True:
        if _WINDOWS_DRIVE_RE.match(rest):
            return tuple(schemes), rest, True
        m = _URI_SCHEME_RE.match(rest)
        if m is None:
            break
        schemes.append(m.group(1).lower())
        rest = rest[m.end() :]
        if len(schemes) > 8:
            break
    return tuple(schemes), rest, False


def normalize_sarif_artifact_uri(raw_uri: str, *, repo_root: str | None = None) -> GateVerdict:
    """Normalize and validate an OASIS SARIF v2.1.0 `artifactLocation.uri` (closes PG-CORE-V22-E9)."""
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return GateVerdict(False, "REJECT_SARIF_EMPTY_URI", detail="Empty SARIF URI")
    if not verify_zero_ascii36(raw_uri):
        return GateVerdict(False, "REJECT_KURAL3_ASCII36", detail="ASCII 36 forbidden by KURAL-3")
    if any(ord(c) < 32 or ord(c) == 127 for c in raw_uri):
        return GateVerdict(False, "REJECT_SARIF_CONTROL_CHAR", detail="Control character in SARIF URI")

    candidate = raw_uri.strip()
    schemes, remainder, is_win_drive = peel_rfc3986_schemes(candidate)
    if schemes:
        return GateVerdict(
            False,
            "REJECT_SARIF_URI_SCHEME",
            escape_id="PG-CORE-V22-E9",
            detail=f"Disallowed RFC 3986 URI scheme chain {schemes}",
            metadata={"schemes": schemes, "remainder": remainder},
        )

    work = candidate.replace("\\", "/")
    if is_win_drive:
        if repo_root is not None:
            norm_root = repo_root.replace("\\", "/").rstrip("/")
            if work.lower().startswith(norm_root.lower() + "/"):
                work = work[len(norm_root) + 1 :]
            else:
                return GateVerdict(False, "REJECT_SARIF_OUTSIDE_REPO_ROOT", metadata={"is_windows_drive": True})
        else:
            work = re.sub(r"\A[a-zA-Z]:/+", "", work)
    elif work.startswith("/"):
        if repo_root is not None:
            norm_root = repo_root.replace("\\", "/").rstrip("/")
            if work.startswith(norm_root + "/"):
                work = work[len(norm_root) + 1 :]
            else:
                return GateVerdict(False, "REJECT_SARIF_ABSOLUTE_PATH", detail=raw_uri)
        else:
            return GateVerdict(False, "REJECT_SARIF_ABSOLUTE_PATH", detail=raw_uri)

    unquoted = urllib.parse.unquote(work).replace("\\", "/")
    if any(seg == ".." for check_s in (work, unquoted) for seg in check_s.split("/")):
        return GateVerdict(False, "REJECT_SARIF_PATH_TRAVERSAL", detail=raw_uri)

    clean_segs = [seg for seg in work.split("/") if seg and seg != "."]
    if not clean_segs:
        return GateVerdict(False, "REJECT_SARIF_EMPTY_NORMALIZED_URI", detail=raw_uri)
    return GateVerdict(
        True,
        "ACCEPT_SARIF_URI_V22",
        detail="Normalized relative SARIF artifact URI",
        metadata={"normalized_uri": posixpath.join(*clean_segs), "is_windows_drive": is_win_drive, "schemes": ()},
    )


# ============================================================================
# Schur-PSD Vendi (`VS_1`, `VS_2 >= 3.0`) Diversity Gate Over Escape Families
# ============================================================================


@dataclass(frozen=True)
class EscapeSpecimen:
    escape_id: str
    subsystem: str
    mechanism: str
    structural_tokens: tuple[str, ...]


CANONICAL_NINE_ESCAPES: tuple[EscapeSpecimen, ...] = (
    EscapeSpecimen("PG-CORE-V22-E1", "lean_gate", "vacuous_compound_neq_neg_true", ("lean_sig", "vacuity_guard", "compound_neq", "neg_true")),
    EscapeSpecimen("PG-CORE-V22-E2", "lean_gate", "dotted_section_scope_pop", ("lean_sig", "scope_stack", "dotted_section", "fqn_shadow")),
    EscapeSpecimen("PG-CORE-V22-E3", "lean_gate", "metaprog_opaquedecl_admitgoal", ("lean_env", "opaque_decl", "admit_goal", "env_add")),
    EscapeSpecimen("PG-CORE-V22-E4", "ast_gate", "intra_fn_scoped_const_env", ("ast_scope", "ast_alloc_bound", "single_assign_const", "range_loop")),
    EscapeSpecimen("PG-CORE-V22-E5", "ast_gate", "recursive_seq_alloc_len", ("ast_alloc_bound", "recursive_envelope", "chained_mult", "listcomp_iter")),
    EscapeSpecimen("PG-CORE-V22-E6", "ast_gate", "dead_param_tuple_and_to_bytes", ("ast_scope", "dead_param_oracle", "tuple_unpack_poskw", "int_to_bytes")),
    EscapeSpecimen("PG-CORE-V22-E7", "slsa_provenance", "canonical_subjects_and_traversal", ("slsa_subject", "path_segment_guard", "canon_dedup", "dotdot_traversal")),
    EscapeSpecimen("PG-CORE-V22-E8", "slsa_provenance", "non_empty_expected_subjects", ("slsa_subject", "vacuity_guard", "empty_dict_quantifier", "sha256_match")),
    EscapeSpecimen("PG-CORE-V22-E9", "sarif_export", "rfc3986_single_colon_scheme", ("path_segment_guard", "rfc3986_scheme", "single_colon_peeler", "win_drive_guard")),
)


def _unit_normalize(vec: list[float]) -> list[float]:
    norm = math.sqrt(sum(v * v for v in vec))
    return [v / norm for v in vec] if norm > 1e-15 else [0.0 for _ in vec]


def _jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> list[float]:
    n = len(matrix)
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    if n <= 1:
        return [a[0][0]] if n == 1 else []
    for _ in range(max_sweeps):
        if sum(a[p][q] * a[p][q] for p in range(n) for q in range(p + 1, n)) < 1e-24:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p], a[q][q], a[p][q], a[q][p] = app - t * apq, aqq + t * apq, 0.0, 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted(a[i][i] for i in range(n))


def build_schur_psd_escape_kernel(
    specimens: Sequence[EscapeSpecimen],
) -> tuple[list[list[float]], list[list[float]], list[list[float]]]:
    """Construct unit-diagonal Gram PSD kernels `K_sub`, `K_tok` and Schur product `K_schur = K_sub o K_tok`."""
    n = len(specimens)
    sub_vocab = sorted({s.subsystem for s in specimens} | {f"mech:{s.mechanism}" for s in specimens})
    sub_idx = {k: idx for idx, k in enumerate(sub_vocab)}
    tok_vocab = sorted({tok for s in specimens for tok in s.structural_tokens} | {f"id:{s.escape_id}" for s in specimens})
    tok_idx = {k: idx for idx, k in enumerate(tok_vocab)}

    u_rows, v_rows = [], []
    for spec in specimens:
        u = [0.0] * len(sub_vocab)
        u[sub_idx[spec.subsystem]] = math.sqrt(0.6)
        u[sub_idx[f"mech:{spec.mechanism}"]] = math.sqrt(0.4)
        u_rows.append(_unit_normalize(u))

        v = [0.0] * len(tok_vocab)
        for tok in spec.structural_tokens:
            v[tok_idx[tok]] = 1.0
        v[tok_idx[f"id:{spec.escape_id}"]] = 0.5
        v_rows.append(_unit_normalize(v))

    k_sub = [[sum(u_rows[i][d] * u_rows[j][d] for d in range(len(sub_vocab))) for j in range(n)] for i in range(n)]
    k_tok = [[sum(v_rows[i][d] * v_rows[j][d] for d in range(len(tok_vocab))) for j in range(n)] for i in range(n)]
    k_schur = [[k_sub[i][j] * k_tok[i][j] for j in range(n)] for i in range(n)]
    return k_sub, k_tok, k_schur


def compute_vendi_scores_from_psd_kernel(k_matrix: Sequence[Sequence[float]]) -> dict[str, Any]:
    n = len(k_matrix)
    if n == 0:
        raise ValueError("Kernel matrix must be non-empty")
    max_asym = max(abs(k_matrix[i][j] - k_matrix[j][i]) for i in range(n) for j in range(n))
    max_diag_err = max(abs(k_matrix[i][i] - 1.0) for i in range(n))
    frob_sq = sum(k_matrix[i][j] * k_matrix[i][j] for i in range(n) for j in range(n))
    eigs = _jacobi_symmetric_eigenvalues(k_matrix)
    min_eig = min(eigs)
    is_psd = (max_asym <= 1e-9) and (max_diag_err <= 1e-9) and (min_eig >= -1e-9)

    probs = [max(0.0, ev) / float(n) for ev in eigs]
    psum = sum(probs)
    if psum > 0.0:
        probs = [p / psum for p in probs]
    vs1 = math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15))
    col_sum = sum(p * p for p in probs)
    vs2 = 1.0 / col_sum if col_sum > 0.0 else 1.0
    vs2_frob = (float(n * n) / frob_sq) if frob_sq > 0.0 else 1.0
    return {
        "n": n,
        "is_psd": is_psd,
        "min_eigenvalue": min_eig,
        "max_asymmetry": max_asym,
        "max_diag_error": max_diag_err,
        "vs1": vs1,
        "vs2": vs2,
        "vs2_frobenius": vs2_frob,
        "eigenvalues_normalized": tuple(probs),
    }


def evaluate_schur_psd_vendi_gate(
    specimens: Sequence[EscapeSpecimen] = CANONICAL_NINE_ESCAPES,
    *,
    min_vs2: float = DEFAULT_MIN_VS2,
) -> GateVerdict:
    if not specimens:
        return GateVerdict(False, "REJECT_VENDI_EMPTY_CORPUS", detail="Empty specimen corpus")
    _, _, k_schur = build_schur_psd_escape_kernel(specimens)
    metrics = compute_vendi_scores_from_psd_kernel(k_schur)
    if not metrics["is_psd"]:
        return GateVerdict(False, "REJECT_VENDI_NON_PSD_KERNEL", metadata=metrics)
    if metrics["vs2"] < min_vs2 or metrics["vs1"] < min_vs2:
        return GateVerdict(
            False,
            "REJECT_VENDI_DIVERSITY_COLLAPSE",
            detail=f"VS_1={metrics['vs1']:.4f}, VS_2={metrics['vs2']:.4f} < {min_vs2:.4f}",
            metadata=metrics,
        )
    return GateVerdict(
        True,
        "ACCEPT_SCHUR_PSD_VENDI_GATE",
        detail=f"VS_1={metrics['vs1']:.4f}, VS_2={metrics['vs2']:.4f} >= {min_vs2:.2f}",
        metadata=metrics,
    )


class ProofGateCoreV22Verifier:
    """Unified production verifier facade across Lean, AST, 6-Ring, SLSA, SARIF, and Vendi gates."""

    def check_lean(
        self, lean_source: str, *, require_print_axioms: bool = True, forbid_imports: bool = False
    ) -> GateVerdict:
        return verify_lean_gate(lean_source, require_print_axioms=require_print_axioms, forbid_imports=forbid_imports)

    def check_ast(self, python_source: str) -> GateVerdict:
        return verify_ast_gate(python_source)

    def check_pure_ast_six_ring(self, python_source: str) -> GateVerdict:
        return verify_pure_ast_six_ring_gate(python_source)

    def check_slsa(
        self,
        statement: Mapping[str, Any],
        expected_subjects: Mapping[str, str] | None,
        *,
        trusted_builder_ids: set[str] | frozenset[str] | None = None,
    ) -> GateVerdict:
        return verify_slsa_provenance(statement, expected_subjects, trusted_builder_ids=trusted_builder_ids)

    def check_sarif_uri(self, raw_uri: str, *, repo_root: str | None = None) -> GateVerdict:
        return normalize_sarif_artifact_uri(raw_uri, repo_root=repo_root)

    def check_vendi_diversity(
        self, specimens: Sequence[EscapeSpecimen] = CANONICAL_NINE_ESCAPES, *, min_vs2: float = DEFAULT_MIN_VS2
    ) -> GateVerdict:
        return evaluate_schur_psd_vendi_gate(specimens, min_vs2=min_vs2)


def _demo_self_check() -> dict[str, Any]:
    verifier = ProofGateCoreV22Verifier()
    vendi = verifier.check_vendi_diversity()
    return {
        "co_names_empty": eval_six_ring_supermodular_kernel.__code__.co_names == (),
        "vendi_accepted": vendi.accepted,
        "vs1": round(vendi.metadata["vs1"], 6),
        "vs2": round(vendi.metadata["vs2"], 6),
        "min_eigenvalue": round(vendi.metadata["min_eigenvalue"], 6),
        "sample_sha256": hashlib.sha256(b"proofgate-core-v2.2").hexdigest(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(_demo_self_check(), indent=2, sort_keys=True))
