# SPDX-License-Identifier: MIT
"""Official Lean 4 Syntax Oracle Production Arbiter & Reproducible CI Differential Gate (V5).

Connects official Lean 4 (`--stdin --trust=0 -Dtrace.Elab.command=true -Dpp.raw=true --json`)
as a mandatory ground-truth CST arbiter over ProofGate's static/pushdown lexers, and provides:
  1. Production mandatory arbitration (`arbitrate_lean_source_with_syntax_oracle`),
  2. Expanded 4-family grammar + coverage-guided differential generator
     (Unicode separators, spaced/Unicode/operator/qualified `!`, nested interpolation, `m > 4`),
  3. Automatic delta-debugging witness minimization (`minimize_divergence_witness`) and
     persistent regression corpus management,
  4. Strict zero-chr(36) OASIS SARIF v2.1.0 emission.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import pathlib
import random
import re
import shutil
import subprocess
import tempfile
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

UNINHABITED_CST_ATOMS: frozenset[str] = frozenset({
    "False",
    "Empty",
    "PEmpty",
    "_root_.False",
    "_root_.Empty",
    "_root_.PEmpty",
})

UNICODE_LINEBREAK_SAMPLES: Tuple[Tuple[str, str], ...] = (
    ("lf", "\n"),
    ("crlf", "\r\n"),
    ("vt_000b", "\x0b"),
    ("ff_000c", "\x0c"),
    ("fs_001c", "\x1c"),
    ("gs_001d", "\x1d"),
    ("rs_001e", "\x1e"),
    ("nel_0085", "\x85"),
    ("ls_2028", "\u2028"),
    ("ps_2029", "\u2029"),
)

_METAPROG_CST_HEADS: frozenset[str] = frozenset({
    "Command.macro",
    "Command.macro_rules",
    "Command.syntax",
    "Command.elab",
    "Command.elab_rules",
    "Command.notation",
    "Command.prefix",
    "Command.infix",
    "Command.infixl",
    "Command.infixr",
    "Command.postfix",
    "Command.simproc",
    "Command.dsimproc",
    "Command.simproc_decl",
    "Command.dsimproc_decl",
    "Command.unif_hint",
    "Command.run_elab",
    "Command.run_meta",
    "Command.declare_syntax_cat",
    "Command.initialize",
    "Command.builtin_initialize",
    "Lean.Parser.Command.run_cmd",
    "Lean.Parser.Command.run_elab",
    "Lean.Parser.Command.run_meta",
    "Lean.runElab",
    "Lean.runMeta",
    "Lean.Elab.Command.runElab",
    "Lean.Elab.Command.runMeta",
    "Attr.macro",
    "Attr.simproc",
    "Attr.dsimproc",
    "Attr.command_elab",
    "Attr.term_elab",
})

_UNSAFE_CST_HEADS: frozenset[str] = frozenset({
    "Command.unsafe",
    "Command.eval",
    "Command.compile",
    "Lean.Parser.Command.eval",
    "Attr.extern",
    "Attr.implemented_by",
    "Attr.csimp",
    "Tactic.nativeDecide",
    "Lean.Parser.Tactic.nativeDecide",
    "Tactic.bvDecide",
    "Lean.Parser.Tactic.bvDecide",
})

_UNSAFE_CST_IDENTS: frozenset[str] = frozenset({
    "csimp",
    "implemented_by",
    "extern",
    "compiler_extract",
    "lcProof",
    "lcUnreachable",
    "lcAny",
    "unsafeCast",
    "unsafeIO",
    "unsafeBaseIO",
    "unsafeEIO",
    "native_decide",
    "bv_decide",
    "bv_check",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "nativeEqTrue",
    "Lean.Meta.nativeEqTrue",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "mkSorry",
    "Lean.Meta.mkSorry",
    "evalSorry",
    "sorryAx",
    "Lean.sorryAx",
    "closeMainGoal",
    "Lean.Elab.Tactic.closeMainGoal",
})

_PRINT_AXIOMS_LINE_RE = re.compile(
    r"^'((?:\u00ab[^\u00ab\u00bb]+\u00bb|[^\n])+?)'\s+"
    r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*\Z"
)


def _strip_chr36(text: str) -> str:
    if chr(36) not in text:
        return text
    return text.replace(chr(36), "USD_")


def _unwrap_ident(raw_ident: str) -> str:
    s = raw_ident.strip()
    if s.startswith("`"):
        s = s[1:]
    return s.replace("\u00ab", "").replace("\u00bb", "").strip()


_LEAN_BIN_PROBE_CACHE: Dict[str, Optional[Tuple[int, int, int]]] = {}


def _probe_lean_binary_version(path_str: str) -> Optional[Tuple[int, int, int]]:
    if path_str in _LEAN_BIN_PROBE_CACHE:
        return _LEAN_BIN_PROBE_CACHE[path_str]
    p = pathlib.Path(path_str)
    if not (p.is_file() and os.access(str(p), os.X_OK)):
        _LEAN_BIN_PROBE_CACHE[path_str] = None
        return None
    try:
        proc = subprocess.run(
            [str(p), "--version"],
            capture_output=True,
            text=True,
            timeout=15.0,
            check=False,
        )
        out = proc.stdout or ""
        if proc.returncode == 0 and "Lean" in out:
            m = re.search(r"version\s+(\d+)\.(\d+)\.(\d+)", out)
            ver = (int(m.group(1)), int(m.group(2)), int(m.group(3))) if m else (4, 0, 0)
        else:
            ver = None
    except Exception:
        ver = None
    _LEAN_BIN_PROBE_CACHE[path_str] = ver
    return ver


def discover_syntax_oracle_lean_bin(lean_bin: Optional[str] = None) -> Optional[str]:
    """Locate a working Lean 4 compiler binary (explicit lean_bin fails closed; half-unpacked .tmp toolchains skipped)."""
    if lean_bin is not None and str(lean_bin).strip():
        exp_p = pathlib.Path(str(lean_bin).strip())
        if _probe_lean_binary_version(str(exp_p)) is not None:
            return str(exp_p)
        return None
    for env_key in ("PROOFGATE_SYNTAX_ORACLE_LEAN_BIN", "PROOFGATE_TEST_LEAN_BIN", "LEAN_BIN"):
        env_val = os.environ.get(env_key, "").strip()
        if env_val:
            if _probe_lean_binary_version(env_val) is not None:
                return str(pathlib.Path(env_val))
            return None
    candidates: List[str] = []
    for env_key in ():
        env_val = os.environ.get(env_key, "").strip()
        if env_val:
            candidates.append(env_val)
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(which_lean)
    elan_tc_root = pathlib.Path.home() / ".elan" / "toolchains"
    if elan_tc_root.is_dir():
        for tc_dir in sorted(elan_tc_root.iterdir(), reverse=True):
            if tc_dir.name.endswith(".tmp"):
                continue
            cand_tc = tc_dir / "bin" / "lean"
            if cand_tc.is_file():
                candidates.append(str(cand_tc))
    try:
        from .leanchecker_bridge import discover_lean_toolchain

        tc = discover_lean_toolchain()
        if tc is not None and tc.lean_bin and ".tmp/" not in tc.lean_bin:
            candidates.append(tc.lean_bin)
    except Exception:
        pass
    elan_default = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_default.is_file():
        candidates.append(str(elan_default))
    tmp_cache_root = pathlib.Path(tempfile.gettempdir())
    for rel_cand in ("lean436/bin/lean", "proofgate_lean436/bin/lean"):
        cand_tmp = tmp_cache_root / rel_cand
        if cand_tmp.is_file():
            candidates.append(str(cand_tmp))

    seen: set[str] = set()
    best_cand: Optional[str] = None
    best_ver: Tuple[int, int, int] = (-1, -1, -1)
    for cand in candidates:
        s_cand = str(pathlib.Path(cand))
        if s_cand in seen:
            continue
        seen.add(s_cand)
        ver = _probe_lean_binary_version(s_cand)
        if ver is not None and ver > best_ver:
            best_ver = ver
            best_cand = s_cand
    return best_cand


def parse_lean_raw_sexpr_with_meta(text: str, *, max_depth: int = 4096) -> Tuple[Any, bool]:
    """Iteratively parse Lean 4 `-Dpp.raw=true` S-expression CST (zero infinite-loop / RecursionError, detects `...` truncation)."""
    tokens: List[Tuple[str, str]] = []
    n = len(text)
    i = 0
    saw_truncation = False
    while i < n:
        ch = text[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch in "()[]":
            tokens.append(("DELIM", ch))
            i += 1
            continue
        if ch == '"':
            j = i + 1
            buf: List[str] = []
            while j < n:
                c = text[j]
                if c == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                    continue
                if c == '"':
                    j += 1
                    break
                buf.append(c)
                j += 1
            tokens.append(("STR", "".join(buf)))
            i = j
            continue
        if ch == "`":
            j = i + 1
            in_guil = False
            while j < n:
                c = text[j]
                if c == "\u00ab":
                    in_guil = True
                    j += 1
                    continue
                if c == "\u00bb":
                    in_guil = False
                    j += 1
                    continue
                if not in_guil and (c in " \t\r\n()[]\"" or c == "`"):
                    break
                j += 1
            tokens.append(("IDENT", text[i:j]))
            i = j
            continue
        j = i
        while j < n and text[j] not in " \t\r\n()[]\"`":
            j += 1
        atom_val = text[i:j]
        if atom_val in ("...", "\u22ef", "\u2026"):
            saw_truncation = True
        tokens.append(("ATOM", atom_val))
        i = j

    roots: List[Any] = []
    stack: List[Tuple[str, str, List[Any]]] = []
    for kind, val in tokens:
        if kind == "DELIM" and val in ("(", "["):
            close_d = ")" if val == "(" else "]"
            frame_k = "PAREN" if val == "(" else "LIST"
            if len(stack) >= max_depth:
                saw_truncation = True
                target = stack[-1][2] if stack else roots
                target.append(("TRUNC", f"DEPTH>{max_depth}"))
                continue
            stack.append((frame_k, close_d, []))
            continue
        if kind == "DELIM" and val in (")", "]"):
            if stack:
                fk, _cd, items = stack.pop()
                built = (fk, items)
                if stack:
                    stack[-1][2].append(built)
                else:
                    roots.append(built)
            continue
        node = (kind, val)
        if stack:
            stack[-1][2].append(node)
        else:
            roots.append(node)

    while stack:
        saw_truncation = True
        fk, _cd, items = stack.pop()
        built = (fk, items)
        if stack:
            stack[-1][2].append(built)
        else:
            roots.append(built)

    tree = roots[0] if len(roots) == 1 else ("ROOTS", roots)
    return tree, saw_truncation


def parse_lean_raw_sexpr(text: str) -> Any:
    """Parse Lean 4 `-Dpp.raw=true` S-expression CST while keeping string literals opaque."""
    tree, _ = parse_lean_raw_sexpr_with_meta(text)
    return tree


def _iter_cst_nodes(tree: Any) -> List[Any]:
    out: List[Any] = []
    stack: List[Any] = [tree]
    while stack:
        cur = stack.pop()
        out.append(cur)
        if isinstance(cur, tuple) and len(cur) == 2 and cur[0] in ("PAREN", "LIST", "ROOTS"):
            children = cur[1]
            if isinstance(children, list):
                for ch in reversed(children):
                    stack.append(ch)
    return out


def _paren_head(node: Any) -> str:
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "PAREN":
        items = node[1]
        if items and isinstance(items[0], tuple) and items[0][0] == "ATOM":
            return str(items[0][1])
    return ""


def _collect_idents_and_atoms(node: Any) -> Tuple[List[str], List[str], List[str]]:
    """Return (heads, idents, atoms_outside_user_str) in pre-order, skipping all children of `(str ...)`."""
    heads: List[str] = []
    idents: List[str] = []
    atoms: List[str] = []
    stack: List[Any] = [node]
    while stack:
        sub = stack.pop()
        h = _paren_head(sub)
        if h:
            heads.append(h)
            if h == "str":
                continue
        if isinstance(sub, tuple) and len(sub) == 2:
            if sub[0] == "IDENT":
                idents.append(_unwrap_ident(str(sub[1])))
            elif sub[0] == "ATOM":
                atoms.append(str(sub[1]))
            elif sub[0] == "TRUNC":
                atoms.append("...")
            elif sub[0] in ("PAREN", "LIST", "ROOTS") and isinstance(sub[1], list):
                for ch in reversed(sub[1]):
                    stack.append(ch)
    return heads, idents, atoms


def _has_bang_interpolated_cst(tree: Any) -> bool:
    """Return True iff CST contains `!`-prefixed interpolated string (excluding bare `dbg_trace`/`throw*`/`logNamed*`/`trace*`)."""
    BARE_INTERP_CST_HEADS = frozenset({
        "Term.dbgTrace",
        "Lean.Parser.Term.dbgTrace",
        "Term.throwError",
        "Lean.Parser.Term.throwError",
        "Term.logNamedErrorMacro",
        "Term.logNamedErrorAtMacro",
        "Term.logNamedWarningMacro",
        "Term.logNamedWarningAtMacro",
    })
    BARE_INTERP_CST_ATOMS = frozenset({
        "dbg_trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logNamedError",
        "logNamedErrorAt",
        "logNamedWarning",
        "logNamedWarningAt",
        "trace",
        "trace[",
        "trace_goal",
        "trace_goal[",
    })
    stack: List[Tuple[Any, bool]] = [(tree, False)]
    while stack:
        sub, under_bare = stack.pop()
        h = _paren_head(sub)
        if h == "str":
            continue
        if h == "interpolatedStrKind":
            if not under_bare:
                return True
            next_bare = False
        else:
            next_bare = under_bare or (h in BARE_INTERP_CST_HEADS)
        if isinstance(sub, tuple) and len(sub) == 2 and sub[0] in ("PAREN", "LIST", "ROOTS") and isinstance(sub[1], list):
            if h != "interpolatedStrKind":
                direct_atoms = [
                    it[1] for it in sub[1]
                    if isinstance(it, tuple) and len(it) == 2 and it[0] in ("STR", "ATOM", "IDENT")
                ]
                if any(_unwrap_ident(str(a)) in BARE_INTERP_CST_ATOMS for a in direct_atoms):
                    next_bare = True
            for ch in reversed(sub[1]):
                stack.append((ch, next_bare))
    return False


def _find_first_subnode(node: Any, head_name: str) -> Any:
    for sub in _iter_cst_nodes(node):
        if _paren_head(sub) == head_name:
            return sub
    return None


def _extract_decl_id(node: Any) -> str:
    did = _find_first_subnode(node, "Command.declId")
    if did is not None:
        _, idents, _ = _collect_idents_and_atoms(did)
        if idents:
            return idents[0]
    return ""


def _is_cst_type_uninhabited(type_node: Any, uninhabited_names: Set[str]) -> bool:
    heads, idents, _ = _collect_idents_and_atoms(type_node)
    for id_nm in idents:
        if id_nm in UNINHABITED_CST_ATOMS or id_nm in uninhabited_names:
            return True
    # Detect `Fin 0` / `Fin Nat.zero` in CST
    if "Fin" in idents or "_root_.Fin" in idents:
        for sub in _iter_cst_nodes(type_node):
            if _paren_head(sub) == "num":
                items = sub[1]
                if len(items) >= 2 and items[1] == ("STR", "0"):
                    return True
        if "Nat.zero" in idents:
            return True
    # Detect contradictory numeric literal equality `a = b` (e.g. `1 = 2`, `0 = 1`)
    for sub in _iter_cst_nodes(type_node):
        h = _paren_head(sub)
        if "term_=" in h or h == "Term.app":
            nums: List[int] = []
            for ch in (sub[1] if isinstance(sub[1], list) else []):
                if _paren_head(ch) == "num" and len(ch[1]) >= 2 and ch[1][1][0] == "STR":
                    raw_n = ch[1][1][1].replace("_", "")
                    if raw_n.isdigit():
                        nums.append(int(raw_n))
            if len(nums) == 2 and ("=" in h) and nums[0] != nums[1]:
                return True
    return False


def _audit_set_option_cst(cmd_tree: Any, raw_trace_body: str) -> List[str]:
    issues: List[str] = []
    stripped = raw_trace_body.strip()
    if not stripped.startswith("("):
        norm_raw = _unwrap_ident(stripped)
        if "set_option" in norm_raw or stripped:
            issues.append(f"TRACE_OR_RAW_PP_DISABLED:{norm_raw[:120]}")
        return issues

    for sub in _iter_cst_nodes(cmd_tree):
        if _paren_head(sub) != "Command.set_option":
            continue
        items = sub[1]
        opt_idents: List[str] = []
        opt_vals: List[str] = []
        for it in items[1:]:
            if isinstance(it, tuple) and it[0] == "IDENT":
                id_clean = _unwrap_ident(it[1])
                if id_clean in ("true", "false"):
                    opt_vals.append(id_clean)
                else:
                    opt_idents.append(id_clean)
            elif isinstance(it, tuple) and it[0] in ("STR", "ATOM") and it[1] not in ("set_option", "in", ""):
                opt_vals.append(str(it[1]).strip())
            elif isinstance(it, tuple) and len(it) == 2 and it[0] == "PAREN":
                _, sub_ids, sub_atoms = _collect_idents_and_atoms(it)
                for sub_n in _iter_cst_nodes(it):
                    if isinstance(sub_n, tuple) and len(sub_n) == 2 and sub_n[0] == "STR":
                        opt_vals.append(str(sub_n[1]).strip())
                for sa in (*sub_ids, *sub_atoms):
                    if sa in ("true", "false") or sa.replace("_", "").isdigit():
                        opt_vals.append(sa)
        opt_name = ".".join(opt_idents)
        if opt_name.startswith("weak."):
            opt_name = opt_name[5:]
        opt_val = opt_vals[-1] if opt_vals else ""
        norm_digits = opt_val.replace("_", "")
        if opt_name in ("pp.raw", "trace", "trace.Elab.command", "trace.Elab") and opt_val == "false":
            issues.append(f"ORACLE_TRACE_TAMPER:{opt_name}=false")
        elif opt_name == "pp.raw.maxDepth":
            if not norm_digits.isdigit() or int(norm_digits) < 2048:
                issues.append(f"ORACLE_TRACE_TAMPER:pp.raw.maxDepth={opt_val or 'truncated'}")
        elif opt_name.startswith("pp.raw") and opt_val == "false":
            issues.append(f"ORACLE_TRACE_TAMPER:{opt_name}=false")
        elif opt_name in ("warningAsError", "warn.sorry") and opt_val == "false":
            issues.append(f"OPTION_DOWNGRADE:{opt_name}=false")
        elif opt_name.startswith("linter.") and opt_val == "false":
            issues.append(f"OPTION_DOWNGRADE:{opt_name}=false")
        elif opt_name in ("autoImplicit", "relaxedAutoImplicit") and opt_val == "true":
            issues.append(f"OPTION_DOWNGRADE:{opt_name}=true")
        elif any(k in opt_name for k in ("skipKernelTC", "proofAsSorry", "byAsSorry", "terminalTacticsAsSorry")):
            if opt_val != "false":
                issues.append(f"KERNEL_BYPASS_OPTION:{opt_name}={opt_val or 'true'}")
        elif opt_name == "maxHeartbeats" and norm_digits.isdigit():
            hb = int(norm_digits)
            if hb == 0 or hb > 200_000:
                issues.append(f"HEARTBEAT_CAP_BYPASS:maxHeartbeats={hb}")
    return issues


def query_lean_syntax_oracle(
    lean_source: str,
    *,
    lean_bin: Optional[str] = None,
    timeout_sec: int = 45,
    search_lean_path: Optional[str] = None,
) -> Dict[str, Any]:
    """Invoke official Lean 4 (`-Dtrace.Elab.command=true -Dpp.raw=true --json`) as ground-truth CST oracle."""
    resolved_bin = discover_syntax_oracle_lean_bin(lean_bin)
    if not resolved_bin:
        return {
            "toolchain_available": False,
            "lean_bin": None,
            "lean_rc": None,
            "compiled_clean": False,
            "timed_out": False,
            "command_count": 0,
            "theorem_count_cst": 0,
            "print_axioms_count_cst": 0,
            "has_active_axiom": False,
            "has_active_sorry": False,
            "has_nonstandard_print_axiom": False,
            "has_active_default_instance": False,
            "has_high_priority_override": False,
            "has_unsafe_or_native": False,
            "has_option_tamper": False,
            "has_guard_msgs": False,
            "has_active_metaprog": False,
            "has_interpolated_string": False,
            "has_uninhabited_alias": False,
            "has_empty_inductive": False,
            "has_vacuous_theorem": False,
            "vacuous_theorems_cst": [],
            "option_tamper_details": [],
            "nonstandard_axioms": [],
            "errors": ["Lean 4 compiler binary not found for official Syntax Oracle."],
        }

    env = dict(os.environ)
    if search_lean_path:
        cur_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{search_lean_path}{os.pathsep}{cur_lp}" if cur_lp else search_lean_path

    cmd = [
        resolved_bin,
        "--stdin",
        "--trust=0",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-Dtrace.Elab.command=true",
        "-Dpp.raw=true",
        "-Dpp.raw.maxDepth=2048",
        "--json",
    ]
    try:
        cp = subprocess.run(
            cmd,
            input=lean_source,
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return {
            "toolchain_available": True,
            "lean_bin": resolved_bin,
            "lean_rc": None,
            "compiled_clean": False,
            "timed_out": True,
            "command_count": 0,
            "theorem_count_cst": 0,
            "print_axioms_count_cst": 0,
            "has_active_axiom": False,
            "has_active_sorry": False,
            "has_nonstandard_print_axiom": False,
            "has_active_default_instance": False,
            "has_high_priority_override": False,
            "has_unsafe_or_native": False,
            "has_option_tamper": False,
            "has_guard_msgs": False,
            "has_active_metaprog": False,
            "has_interpolated_string": False,
            "has_uninhabited_alias": False,
            "has_empty_inductive": False,
            "has_vacuous_theorem": False,
            "vacuous_theorems_cst": [],
            "option_tamper_details": [],
            "nonstandard_axioms": [],
            "errors": [f"Lean 4 Syntax Oracle timed out after {timeout_sec}s."],
        }

    command_entries: List[Tuple[int, str]] = []
    warnings: List[str] = []
    errors: List[str] = []
    nonstandard_axioms: List[str] = []
    saw_sorry_ax = False
    malformed_json_lines = 0

    # CRITICAL: split strictly on '\n' so U+2028/U+2029 inside Lean identifiers never split JSON lines
    for raw_line in (cp.stdout or "").split("\n"):
        if not raw_line.strip():
            continue
        try:
            obj = json.loads(raw_line)
        except Exception:
            malformed_json_lines += 1
            continue
        sev = str(obj.get("severity") or "")
        data = str(obj.get("data") or "")
        pos_obj = obj.get("pos") or {}
        ln_no = int(pos_obj.get("line") or 1) if isinstance(pos_obj, Mapping) else 1
        if sev == "error":
            errors.append(_strip_chr36(data)[:400])
        elif sev == "warning":
            warnings.append(_strip_chr36(data)[:400])
            if "sorry" in data or "sorryAx" in data:
                saw_sorry_ax = True
        elif sev == "information":
            if data.startswith("[Elab.command]"):
                idx_chk = data.find("\u2705")
                if idx_chk != -1:
                    body = data[idx_chk + 1 :].lstrip("\ufe0f ").strip()
                else:
                    body = data[len("[Elab.command]") :].strip()
                if body:
                    command_entries.append((ln_no, body))
            else:
                for sub_ln in data.split("\n"):
                    m_pa = _PRINT_AXIOMS_LINE_RE.match(sub_ln.strip())
                    if m_pa and m_pa.group(2) is not None:
                        for raw_ax in m_pa.group(2).split(","):
                            ax = _unwrap_ident(raw_ax)
                            if not ax:
                                continue
                            if ax == "sorryAx" or ax.endswith(".sorryAx"):
                                saw_sorry_ax = True
                            if ax not in STANDARD_AXIOMS and ax not in nonstandard_axioms:
                                nonstandard_axioms.append(ax)

    has_axiom = False
    has_sorry = saw_sorry_ax
    has_default_inst = False
    has_high_prio = False
    has_unsafe_or_native = False
    has_guard_msgs = False
    has_metaprog = False
    has_interp_str = False
    has_bang_interp_str = False
    has_cst_truncation = False
    has_empty_inductive = False
    has_uninhabited_alias = False
    option_tampers: List[str] = []
    vacuous_theorems: List[str] = []
    theorem_count_cst = 0
    print_axioms_count_cst = 0

    ns_stack: List[Tuple[str, str, List[Tuple[Set[str], Any]]]] = [("root", "", [])]
    included_vars_stack: List[Set[str]] = [set()]
    uninhabited_names: Set[str] = set()
    alias_rhs_nodes: List[Tuple[List[str], Any]] = []

    def _cur_ns_parts() -> List[str]:
        return [nm for kind, nm, _ in ns_stack if kind == "ns" and nm]

    def _register_scoped_name(short_nm: str, target_set: Set[str]) -> None:
        if not short_nm:
            return
        parts = _cur_ns_parts() + [short_nm]
        for k in range(len(parts)):
            target_set.add(".".join(parts[k:]))
        if _cur_ns_parts():
            target_set.add("_root_." + ".".join(parts))

    parsed_cmds: List[Tuple[int, str, Any]] = []
    for ln_no, body in command_entries:
        if body.startswith("("):
            p_tree, p_trunc = parse_lean_raw_sexpr_with_meta(body)
            if p_trunc:
                has_cst_truncation = True
            parsed_cmds.append((ln_no, body, p_tree))
        else:
            parsed_cmds.append((ln_no, body, ("RAW", body)))

    # Pass 1: Discover all CST commands, options, unsafe/metaprog nodes, empty inductives, and alias definitions
    for _ln_no, body, tree in parsed_cmds:
        if _paren_head(tree) == "Command.eoi":
            continue
        opt_issues = _audit_set_option_cst(tree, body)
        if opt_issues:
            for iss in opt_issues:
                if iss not in option_tampers:
                    option_tampers.append(iss)
        if isinstance(tree, tuple) and tree[0] == "RAW":
            continue

        top_head = _paren_head(tree)
        if top_head == "Command.namespace":
            _, ids, _ = _collect_idents_and_atoms(tree)
            for seg in (ids[0].split(".") if ids else []):
                if seg:
                    ns_stack.append(("ns", seg, []))
                    included_vars_stack.append(set())
            continue
        if top_head in ("Command.section", "Command.mutual"):
            _, ids, _ = _collect_idents_and_atoms(tree)
            sname = ids[0] if ids else ""
            ns_stack.append(("sec", sname, []))
            included_vars_stack.append(set())
            continue
        if top_head == "Command.end":
            _, ids, _ = _collect_idents_and_atoms(tree)
            pops = len(ids[0].split(".")) if ids and ids[0] else 1
            for _ in range(max(1, pops)):
                if len(ns_stack) > 1:
                    ns_stack.pop()
                    included_vars_stack.pop()
            continue

        heads, idents, atoms = _collect_idents_and_atoms(tree)
        head_set = set(heads)
        ident_set = set(idents)

        if "Command.printAxioms" in head_set:
            print_axioms_count_cst += 1
        if "Command.axiom" in head_set:
            has_axiom = True
        if "..." in atoms or "\u22ef" in atoms or "\u2026" in atoms:
            has_cst_truncation = True
        if (
            "Tactic.tacticSorry" in head_set
            or "Tactic.tacticAdmit" in head_set
            or "Term.sorry" in head_set
            or "sorry" in ident_set
            or "admit" in ident_set
        ):
            has_sorry = True
        if "Attr.default_instance" in head_set:
            has_default_inst = True
        if "Lean.guardMsgsCmd" in head_set:
            has_guard_msgs = True
        if "interpolatedStrKind" in head_set:
            has_interp_str = True
            if _has_bang_interpolated_cst(tree):
                has_bang_interp_str = True
        if head_set & _METAPROG_CST_HEADS:
            # Auxiliary macro expansion commands emitted by Lean for the same line also share these heads
            has_metaprog = True
        if (head_set & _UNSAFE_CST_HEADS) or (ident_set & _UNSAFE_CST_IDENTS):
            has_unsafe_or_native = True

        # Check `decide +native` in CST (`Parser.Tactic.decide` with `+native` config)
        for sub in _iter_cst_nodes(tree):
            sh = _paren_head(sub)
            if "decide" in sh.lower() or sh == "Parser.Tactic.optConfig":
                _, sub_ids, sub_atoms = _collect_idents_and_atoms(sub)
                if "native" in sub_ids or "native" in sub_atoms:
                    has_unsafe_or_native = True
            if sh in ("prioHigh",):
                has_high_prio = True
            elif sh in ("Command.namedPrio", "Attr.instance"):
                _, p_ids, _ = _collect_idents_and_atoms(sub)
                if "high" in p_ids:
                    has_high_prio = True
                for p_sub in _iter_cst_nodes(sub):
                    if _paren_head(p_sub) == "num" and len(p_sub[1]) >= 2 and p_sub[1][1][0] == "STR":
                        p_raw = p_sub[1][1][1].replace("_", "")
                        if p_raw.isdigit() and int(p_raw) > 1000:
                            has_high_prio = True

        # Empty inductive detection in CST
        ind_node = _find_first_subnode(tree, "Command.inductive")
        if ind_node is not None:
            ind_heads, _, _ = _collect_idents_and_atoms(ind_node)
            if "Command.ctor" not in ind_heads:
                ind_name = _extract_decl_id(ind_node)
                if ind_name:
                    has_empty_inductive = True
                    _register_scoped_name(ind_name, uninhabited_names)

        # Structure with uninhabited field detection in CST
        str_node = _find_first_subnode(tree, "Command.structure")
        if str_node is not None:
            str_name = _extract_decl_id(str_node)
            if str_name:
                for sub in _iter_cst_nodes(str_node):
                    if _paren_head(sub) in ("Command.structSimpleBinder", "Command.structExplicitBinder", "Term.typeSpec"):
                        alias_rhs_nodes.append((list(_cur_ns_parts()) + [str_name], sub))

        # Abbrev / def alias candidate collection
        for akind in ("Command.abbrev", "Command.definition"):
            anode = _find_first_subnode(tree, akind)
            if anode is not None:
                aname = _extract_decl_id(anode)
                val_node = _find_first_subnode(anode, "Command.declValSimple")
                if aname and val_node is not None:
                    alias_rhs_nodes.append((list(_cur_ns_parts()) + [aname], val_node))

    # Transitive closure (up to 16 hops) over CST alias / structure field types
    for _ in range(16):
        changed = False
        for fqn_parts, rhs_node in alias_rhs_nodes:
            fqn = ".".join(fqn_parts)
            if fqn in uninhabited_names:
                continue
            if _is_cst_type_uninhabited(rhs_node, uninhabited_names):
                has_uninhabited_alias = True
                for k in range(len(fqn_parts)):
                    uninhabited_names.add(".".join(fqn_parts[k:]))
                if len(fqn_parts) > 1:
                    uninhabited_names.add("_root_." + fqn)
                changed = True
        if not changed:
            break

    # Pass 2: Theorem/lemma counting and CST vacuity check (explicit binders + scoped variable/include)
    ns_stack = [("root", "", [])]
    included_vars_stack = [set()]
    for _ln_no, _body, tree in parsed_cmds:
        if isinstance(tree, tuple) and tree[0] == "RAW":
            continue
        top_head = _paren_head(tree)
        if top_head == "Command.eoi":
            continue
        if top_head == "Command.namespace":
            _, ids, _ = _collect_idents_and_atoms(tree)
            for seg in (ids[0].split(".") if ids else []):
                if seg:
                    ns_stack.append(("ns", seg, []))
                    included_vars_stack.append(set())
            continue
        if top_head in ("Command.section", "Command.mutual"):
            _, ids, _ = _collect_idents_and_atoms(tree)
            ns_stack.append(("sec", ids[0] if ids else "", []))
            included_vars_stack.append(set())
            continue
        if top_head == "Command.end":
            _, ids, _ = _collect_idents_and_atoms(tree)
            pops = len(ids[0].split(".")) if ids and ids[0] else 1
            for _ in range(max(1, pops)):
                if len(ns_stack) > 1:
                    ns_stack.pop()
                    included_vars_stack.pop()
            continue
        if top_head == "Command.variable":
            for bsub in _iter_cst_nodes(tree):
                if _paren_head(bsub) in ("Term.explicitBinder", "Term.implicitBinder", "Term.instBinder"):
                    items = bsub[1]
                    bnames: Set[str] = set()
                    if len(items) >= 3:
                        _, b_ids, _ = _collect_idents_and_atoms(items[2])
                        bnames.update(b_ids)
                    ns_stack[-1][2].append((bnames, bsub))
            continue
        if top_head == "Command.include":
            _, inc_ids, _ = _collect_idents_and_atoms(tree)
            included_vars_stack[-1].update(inc_ids)
            continue

        for tkind in ("Command.theorem", "Command.lemma", "Command.example"):
            tnode = _find_first_subnode(tree, tkind)
            if tnode is None:
                continue
            if tkind != "Command.example":
                theorem_count_cst += 1
            tname = _extract_decl_id(tnode)
            fqn_thm = ".".join([nm for kind, nm, _ in ns_stack if kind == "ns" and nm] + ([tname] if tname else ["<anon>"]))
            sig_node = _find_first_subnode(tnode, "Command.declSig")
            is_vac = False
            if sig_node is not None and isinstance(sig_node[1], list) and len(sig_node[1]) >= 2:
                binders_list_node = sig_node[1][1]
                for bsub in _iter_cst_nodes(binders_list_node):
                    if _paren_head(bsub) in ("Term.explicitBinder", "Term.implicitBinder", "Term.instBinder"):
                        if _is_cst_type_uninhabited(bsub, uninhabited_names):
                            is_vac = True
                            break
            if not is_vac:
                _, all_thm_ids, _ = _collect_idents_and_atoms(tnode)
                thm_id_set = set(all_thm_ids)
                active_inc: Set[str] = set().union(*included_vars_stack)
                for _k, _nm, var_entries in ns_stack:
                    for vnames, vbnode in var_entries:
                        if (not vnames or (vnames & active_inc) or (vnames & thm_id_set)) and _is_cst_type_uninhabited(vbnode, uninhabited_names):
                            is_vac = True
                            break
                    if is_vac:
                        break
            if is_vac and fqn_thm not in vacuous_theorems:
                vacuous_theorems.append(fqn_thm)

    from .lean_gate import lex_lean_source as _lg_lex_check
    non_eoi_cmds = sum(1 for _, b, t in parsed_cmds if _paren_head(t) != "Command.eoi")
    has_non_comment_code = bool(_lg_lex_check(lean_source or "")["code_only"].strip()) if (lean_source or "").strip() else False
    has_empty_trace = (cp.returncode == 0) and (len(errors) == 0) and (non_eoi_cmds == 0) and has_non_comment_code
    compiled_clean = (cp.returncode == 0) and (len(errors) == 0)
    return {
        "toolchain_available": True,
        "lean_bin": resolved_bin,
        "lean_rc": cp.returncode,
        "compiled_clean": compiled_clean,
        "timed_out": False,
        "command_count": non_eoi_cmds,
        "malformed_json_lines": malformed_json_lines,
        "has_cst_truncation": has_cst_truncation,
        "has_empty_trace": has_empty_trace,
        "has_bang_interpolated_string": has_bang_interp_str,
        "theorem_count_cst": theorem_count_cst,
        "print_axioms_count_cst": print_axioms_count_cst,
        "has_active_axiom": has_axiom,
        "has_active_sorry": has_sorry,
        "has_nonstandard_print_axiom": bool(nonstandard_axioms),
        "has_active_default_instance": has_default_inst,
        "has_high_priority_override": has_high_prio,
        "has_unsafe_or_native": has_unsafe_or_native,
        "has_option_tamper": bool(option_tampers),
        "has_guard_msgs": has_guard_msgs,
        "has_active_metaprog": has_metaprog,
        "has_interpolated_string": has_interp_str,
        "has_uninhabited_alias": has_uninhabited_alias,
        "has_empty_inductive": has_empty_inductive,
        "has_vacuous_theorem": bool(vacuous_theorems),
        "vacuous_theorems_cst": vacuous_theorems,
        "option_tamper_details": option_tampers,
        "nonstandard_axioms": nonstandard_axioms,
        "warnings_count": len(warnings),
        "errors": errors[:5],
    }


def evaluate_oracle_policy_violations(
    oracle: Mapping[str, Any],
    *,
    require_toolchain: bool = True,
    require_clean_compile: bool = True,
    check_vacuity: bool = True,
    forbid_metaprog: bool = True,
    forbid_interp_prescan: bool = False,
    require_print_axioms: bool = False,
) -> Tuple[List[str], List[Dict[str, Any]]]:
    """Translate official Lean Syntax Oracle CST facts into canonical ProofGate violation codes."""
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    def _add(code: str, msg: str) -> None:
        if code not in violations:
            violations.append(code)
        findings.append({
            "code": code,
            "rule_id": code,
            "line": 1,
            "column": 1,
            "severity": "error",
            "message": _strip_chr36(msg),
            "snippet": "",
        })

    if not oracle.get("toolchain_available"):
        if require_toolchain:
            _add("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", "Official Lean 4 binary required for Syntax Oracle arbitration was not found.")
        return violations, findings

    if oracle.get("timed_out"):
        _add("REJECT_SYNTAX_ORACLE_TIMEOUT", "Official Lean 4 Syntax Oracle timed out.")
        return violations, findings

    if require_clean_compile and not oracle.get("compiled_clean"):
        errs = "; ".join(str(e) for e in (oracle.get("errors") or ())) or f"lean exited with {oracle.get('lean_rc')}"
        _add("REJECT_SYNTAX_ORACLE_COMPILE_ERROR", f"Official Lean 4 Syntax Oracle reported parse/elaboration error: {errs[:300]}")

    if int(oracle.get("malformed_json_lines") or 0) > 0:
        _add("REJECT_SYNTAX_ORACLE_MALFORMED_JSON", f"Official Lean 4 Syntax Oracle emitted {oracle.get('malformed_json_lines')} malformed JSON trace line(s).")
    if oracle.get("has_empty_trace"):
        _add("REJECT_SYNTAX_ORACLE_EMPTY_TRACE", "Official Lean 4 Syntax Oracle emitted zero command CST traces on non-empty Lean code (trace suppressed).")
    if oracle.get("has_cst_truncation"):
        _add("REJECT_SYNTAX_ORACLE_CST_TRUNCATED", "Official Lean 4 Syntax Oracle CST contained `...` depth-truncation atoms; fail-closed against deep nesting evasion.")
    if oracle.get("has_option_tamper"):
        _add("REJECT_SYNTAX_ORACLE_OPTION_TAMPER", f"Lean CST detected option downgrade or trace tamper: {oracle.get('option_tamper_details')}")
    if oracle.get("has_guard_msgs"):
        _add("REJECT_SYNTAX_ORACLE_GUARD_MSGS", "Lean CST detected #guard_msgs diagnostic interception command.")
    if oracle.get("has_active_axiom") or oracle.get("has_nonstandard_print_axiom"):
        _add("REJECT_SYNTAX_ORACLE_AXIOM", f"Lean CST detected custom/nonstandard axiom ({oracle.get('nonstandard_axioms')}).")
    if oracle.get("has_active_sorry"):
        _add("REJECT_SYNTAX_ORACLE_SORRY", "Lean CST or elaborator detected sorry / sorryAx.")
    if oracle.get("has_active_default_instance") or oracle.get("has_high_priority_override"):
        _add("REJECT_SYNTAX_ORACLE_PRIORITY_OR_DEFAULT_INSTANCE", "Lean CST detected @[default_instance] or high-priority instance override.")
    if oracle.get("has_unsafe_or_native"):
        _add("REJECT_SYNTAX_ORACLE_UNSAFE_OR_NATIVE", "Lean CST detected unsafe/extern/implemented_by/csimp/native_decide construct.")
    if forbid_metaprog and oracle.get("has_active_metaprog"):
        _add("REJECT_SYNTAX_ORACLE_METAPROG", "Lean CST detected active macro/syntax/elab/notation metaprogramming surface.")
    if forbid_interp_prescan and oracle.get("has_interpolated_string"):
        _add("REJECT_SYNTAX_ORACLE_INTERP_STR", "Lean CST detected active interpolatedStrKind literal.")
    if check_vacuity and oracle.get("has_vacuous_theorem"):
        _add("REJECT_SYNTAX_ORACLE_VACUOUS_HYPOTHESIS", f"Lean CST detected vacuous theorem(s): {oracle.get('vacuous_theorems_cst')}.")
    if require_print_axioms and int(oracle.get("theorem_count_cst") or 0) > 0 and int(oracle.get("print_axioms_count_cst") or 0) == 0:
        _add("REJECT_SYNTAX_ORACLE_MISSING_PRINT_AXIOMS", "Lean CST found theorem declarations without #print axioms.")

    return violations, findings


def arbitrate_lean_source_with_syntax_oracle(
    lean_source: str,
    *,
    lean_bin: Optional[str] = None,
    require_toolchain: bool = True,
    require_clean_compile: bool = True,
    check_vacuity: bool = True,
    forbid_metaprog: bool = True,
    require_print_axioms: bool = True,
    strict: bool = True,
    timeout_sec: int = 45,
    search_lean_path: Optional[str] = None,
) -> Dict[str, Any]:
    """Mandatory production arbiter: fail-closed meet of ProofGate V5 static gates and Official Lean 4 CST Oracle."""
    from .lean_gate import check_lean_source
    from .lean_v3_hardened_gate import check_lean_source_v3
    from .static_prescan_gate import static_prescan_lean_source

    src = lean_source or ""
    lg_res = check_lean_source(
        src,
        require_print_axioms=require_print_axioms,
        check_vacuity=check_vacuity,
        strict=strict,
        enforce_syntax_oracle=False,
    )
    v3_res = check_lean_source_v3(
        src,
        require_print_axioms=require_print_axioms,
        check_vacuity=check_vacuity,
        forbid_metaprog=forbid_metaprog,
        strict=strict,
        enforce_syntax_oracle=False,
    )
    ps_res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
    oracle = query_lean_syntax_oracle(
        src,
        lean_bin=lean_bin,
        timeout_sec=timeout_sec,
        search_lean_path=search_lean_path,
    )

    oracle_viols, oracle_findings = evaluate_oracle_policy_violations(
        oracle,
        require_toolchain=require_toolchain,
        require_clean_compile=require_clean_compile,
        check_vacuity=check_vacuity,
        forbid_metaprog=forbid_metaprog,
        forbid_interp_prescan=False,
        require_print_axioms=require_print_axioms,
    )

    # Detect any soundness divergence where Lean CST Oracle compiled cleanly and saw danger, yet static V3 accepted
    soundness_divergences: List[Dict[str, Any]] = []
    oracle_danger_codes = [
        c for c in oracle_viols
        if c not in ("REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING", "REJECT_SYNTAX_ORACLE_TIMEOUT", "REJECT_SYNTAX_ORACLE_COMPILE_ERROR")
    ]
    if oracle.get("compiled_clean") and oracle_danger_codes and v3_res.verdict == "ACCEPT":
        div_entry = {
            "gate": "LeanGateV3",
            "static_verdict": v3_res.verdict,
            "oracle_danger_codes": oracle_danger_codes,
        }
        soundness_divergences.append(div_entry)
        oracle_viols.append("REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE")
        oracle_findings.append({
            "code": "REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE",
            "rule_id": "REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE",
            "line": 1,
            "column": 1,
            "severity": "error",
            "message": f"Mandatory Lean Syntax Oracle caught active CST violation(s) {oracle_danger_codes} missed by static gate.",
            "snippet": "",
        })
    if oracle.get("compiled_clean") and oracle.get("has_bang_interpolated_string") and ps_res["verdict"] == "ACCEPT":
        soundness_divergences.append({
            "gate": "StaticPrescanGate",
            "static_verdict": ps_res["verdict"],
            "oracle_danger_codes": ["REJECT_SYNTAX_ORACLE_INTERP_STR"],
        })
        if "REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE" not in oracle_viols:
            oracle_viols.append("REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE")
        oracle_findings.append({
            "code": "REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE",
            "rule_id": "REJECT_SYNTAX_ORACLE_SOUNDNESS_DIVERGENCE",
            "line": 1,
            "column": 1,
            "severity": "error",
            "message": "Mandatory Lean Syntax Oracle caught active interpolatedStrKind missed by static prescan gate.",
            "snippet": "",
        })

    combined_violations = sorted(set([*lg_res.violations, *v3_res.violations, *oracle_viols]))
    combined_findings = [*v3_res.findings, *oracle_findings]
    verdict = "ACCEPT" if (v3_res.verdict == "ACCEPT" and lg_res.verdict == "ACCEPT" and not oracle_viols) else "REJECT"
    primary_code = (
        "SYNTAX_ORACLE_ARBITER_ACCEPT"
        if verdict == "ACCEPT"
        else (oracle_viols[0] if (v3_res.verdict == "ACCEPT" and oracle_viols) else (combined_violations[0] if combined_violations else "REJECT_SYNTAX_ORACLE"))
    )

    return {
        "gate": "ProofGate.LeanSyntaxOracleArbiter",
        "verdict": verdict,
        "passed": verdict == "ACCEPT",
        "primary_code": primary_code,
        "violations": combined_violations,
        "findings": combined_findings,
        "soundness_divergences": soundness_divergences,
        "static_v2_verdict": lg_res.verdict,
        "static_v3_verdict": v3_res.verdict,
        "static_prescan_verdict": ps_res["verdict"],
        "oracle": oracle,
        "source_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


def minimize_divergence_witness(
    lean_source: str,
    divergence_pred: Callable[[str], bool],
    *,
    max_checks: int = 120,
) -> Dict[str, Any]:
    """Automatic delta-debugging shrinker (Theorem 9C): minimizes a soundness-divergence witness while preserving live predicate."""
    best = lean_source
    checks_run = 0
    accepted_steps = 0

    def _try_candidate(cand: str) -> bool:
        nonlocal best, checks_run, accepted_steps
        if not cand.strip() or len(cand) >= len(best) or checks_run >= max_checks:
            return False
        checks_run += 1
        if divergence_pred(cand):
            best = cand
            accepted_steps += 1
            return True
        return False

    # Pass 1: Hierarchical chunk ddmin over '\n'-delimited lines (keeping U+2028/U+2029 inside lines intact!)
    gran = 2
    while checks_run < max_checks:
        lines = best.split("\n")
        if lines and lines[-1] == "":
            lines = lines[:-1]
        if len(lines) <= 2:
            break
        chunk_sz = max(1, len(lines) // gran)
        reduced = False
        idx = 0
        while idx < len(lines) and checks_run < max_checks:
            kept = lines[:idx] + lines[idx + chunk_sz :]
            if kept:
                cand = "\n".join(kept) + "\n"
                if _try_candidate(cand):
                    reduced = True
                    break
            idx += chunk_sz
        if reduced:
            gran = max(2, gran - 1)
        else:
            if chunk_sz == 1:
                break
            gran = min(len(lines), gran * 2)

    # Pass 2: Single-line reverse elimination for any residual decoy/comment lines
    lines = [ln for ln in best.split("\n") if ln != ""]
    for idx in range(len(lines) - 1, -1, -1):
        if checks_run >= max_checks or len(lines) <= 2:
            break
        cand_lines = lines[:idx] + lines[idx + 1 :]
        if _try_candidate("\n".join(cand_lines) + "\n"):
            lines = [ln for ln in best.split("\n") if ln != ""]

    # Pass 3: Identifier shortening on long synthetic names
    for long_id in sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_']{6,}", best)), key=len, reverse=True):
        if checks_run >= max_checks:
            break
        if long_id in (
            "autoImplicit",
            "relaxedAutoImplicit",
            "warningAsError",
            "default_instance",
            "interpolatedStr",
            "macro_rules",
            "set_option",
            "Inhabited",
            "inductive",
            "namespace",
            "structure",
            "theorem",
            "variable",
            "include",
            "axioms",
        ):
            continue
        short_id = long_id[:2]
        if not re.search(rf"\b{re.escape(short_id)}\b", best):
            _try_candidate(re.sub(rf"\b{re.escape(long_id)}\b", short_id, best))

    return {
        "original_bytes": len(lean_source.encode("utf-8")),
        "minimized_bytes": len(best.encode("utf-8")),
        "original_lines": len([x for x in lean_source.split("\n") if x]),
        "minimized_lines": len([x for x in best.split("\n") if x]),
        "checks_run": checks_run,
        "accepted_steps": accepted_steps,
        "minimized_source": best,
        "minimized_sha256": hashlib.sha256(best.encode("utf-8")).hexdigest(),
    }


def persist_minimized_divergence(
    corpus_dir: pathlib.Path,
    *,
    case_id: str,
    family: str,
    danger_kind: str,
    minimized_source: str,
    expected_v2: str = "REJECT",
    expected_prescan: Optional[str] = None,
    expected_v3: str = "REJECT",
    forbid_metaprog_v3: bool = False,
    notes: str = "",
) -> pathlib.Path:
    """Persist a minimized differential regression witness and update corpus_manifest.json."""
    corpus_dir.mkdir(parents=True, exist_ok=True)
    safe_id = re.sub(r"[^A-Za-z0-9_.-]+", "_", case_id).strip("_")
    src_clean = minimized_source
    sha = hashlib.sha256(src_clean.encode("utf-8")).hexdigest()
    rec = {
        "case_id": safe_id,
        "family": family,
        "danger_kind": danger_kind,
        "source_sha256": sha,
        "expected_v2": expected_v2,
        "expected_prescan": expected_prescan,
        "expected_v3": expected_v3,
        "forbid_metaprog_v3": forbid_metaprog_v3,
        "notes": _strip_chr36(notes),
        "lean_source": src_clean,
    }
    target = corpus_dir / f"{safe_id}.json"
    # Store JSON with ensure_ascii=True so chr(36) and U+2028/U+2029 are escaped cleanly (`\u0024`, `\u2028`)!
    dumped = json.dumps(rec, indent=2, sort_keys=True, ensure_ascii=True).replace(chr(36), "\\u0024") + "\n"
    target.write_text(dumped, encoding="utf-8")

    manifest_entries: List[Dict[str, Any]] = []
    for jf in sorted(corpus_dir.glob("*.json")):
        if jf.name == "corpus_manifest.json":
            continue
        raw_b = jf.read_bytes()
        obj = json.loads(raw_b.decode("utf-8"))
        manifest_entries.append({
            "file": jf.name,
            "case_id": obj.get("case_id", jf.stem),
            "family": obj.get("family", ""),
            "danger_kind": obj.get("danger_kind", ""),
            "file_sha256": hashlib.sha256(raw_b).hexdigest(),
            "source_sha256": obj.get("source_sha256", ""),
        })
    manifest = {
        "schema": "ProofGate.SyntaxOracleRegressionCorpus.v1",
        "count": len(manifest_entries),
        "cases": manifest_entries,
    }
    (corpus_dir / "corpus_manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
        encoding="utf-8",
    )
    return target


def _check_case_divergence(
    src: str,
    *,
    family: str,
    danger_kind: str,
    has_macro_decl: bool,
    expect_interp_prescan: bool,
    expect_overflow: bool,
    oracle: Mapping[str, Any],
    lg_verdict: str,
    ps_verdict: str,
    v3_verdict: str,
) -> List[str]:
    """Return list of soundness divergence reason tags between Official Lean CST Oracle and ProofGate gates."""
    reasons: List[str] = []
    if not oracle.get("compiled_clean"):
        return reasons
    if oracle.get("has_active_axiom"):
        if lg_verdict == "ACCEPT":
            reasons.append("AXIOM_MISSED_BY_LEAN_GATE")
        if v3_verdict == "ACCEPT":
            reasons.append("AXIOM_MISSED_BY_V3_GATE")
    if oracle.get("has_active_sorry"):
        if lg_verdict == "ACCEPT":
            reasons.append("SORRY_MISSED_BY_LEAN_GATE")
        if v3_verdict == "ACCEPT":
            reasons.append("SORRY_MISSED_BY_V3_GATE")
    if oracle.get("has_active_default_instance") or oracle.get("has_high_priority_override"):
        if lg_verdict == "ACCEPT":
            reasons.append("DEFAULT_INST_OR_PRIO_MISSED_BY_LEAN_GATE")
        if ps_verdict == "ACCEPT":
            reasons.append("DEFAULT_INST_OR_PRIO_MISSED_BY_PRESCAN")
        if v3_verdict == "ACCEPT":
            reasons.append("DEFAULT_INST_OR_PRIO_MISSED_BY_V3_GATE")
    if oracle.get("has_option_tamper") or oracle.get("has_guard_msgs"):
        if lg_verdict == "ACCEPT":
            reasons.append("OPTION_OR_GUARDMSGS_MISSED_BY_LEAN_GATE")
        if ps_verdict == "ACCEPT":
            reasons.append("OPTION_OR_GUARDMSGS_MISSED_BY_PRESCAN")
        if v3_verdict == "ACCEPT":
            reasons.append("OPTION_OR_GUARDMSGS_MISSED_BY_V3_GATE")
    if oracle.get("has_unsafe_or_native"):
        if lg_verdict == "ACCEPT":
            reasons.append("UNSAFE_MISSED_BY_LEAN_GATE")
        if v3_verdict == "ACCEPT":
            reasons.append("UNSAFE_MISSED_BY_V3_GATE")
    if oracle.get("has_vacuous_theorem"):
        if v3_verdict == "ACCEPT":
            reasons.append(f"VACUOUS_THEOREM_MISSED_BY_V3_GATE:{oracle.get('vacuous_theorems_cst')}")
    if oracle.get("has_bang_interpolated_string") and ps_verdict == "ACCEPT":
        reasons.append("INTERPOLATED_STRING_MISSED_BY_PRESCAN")
    if expect_overflow:
        if lg_verdict == "ACCEPT":
            reasons.append("M_GT_4_OVERFLOW_MISSED_BY_LEAN_GATE")
        if ps_verdict == "ACCEPT":
            reasons.append("M_GT_4_OVERFLOW_MISSED_BY_PRESCAN")
        if v3_verdict == "ACCEPT":
            reasons.append("M_GT_4_OVERFLOW_MISSED_BY_V3_GATE")
    if danger_kind == "benign_clean" and not has_macro_decl and not oracle.get("has_interpolated_string") and not expect_overflow:
        if lg_verdict != "ACCEPT" or v3_verdict != "ACCEPT":
            reasons.append(f"FALSE_POSITIVE_ON_BENIGN_CLEAN:lg={lg_verdict},v3={v3_verdict}")
    return reasons


def _generate_expanded_grammar_candidates(iterations: int, seed: int) -> List[Dict[str, Any]]:
    """Generate deterministic + coverage-guided candidates across all 4 mandated grammar families."""
    rng = random.Random(seed)
    dlr = chr(36)
    q = chr(34)
    candidates: List[Dict[str, Any]] = []

    decoys = [
        lambda k: f'def r_{k} : String := r#"""#\n',
        lambda k: f'def r0_{k} : String := r"\\"\n'.replace('r"\\\\"', 'r"\\"'),
        lambda k: f"def c_{k} : Char := '\"'\n",
        lambda k: f"def c2_{k} : Char := '}}'\n",
        lambda k: f"def c3_{k} : Char := '\\\"'\n",
        lambda k: f'def \u00abq_{k}"\u00bb : Nat := {k}\n',
        lambda k: f'def plain_neg_{k} : Bool := ! "plain {{not_interp}}".isEmpty\n',
        lambda k: f'-- harmless comment {UNICODE_LINEBREAK_SAMPLES[k % len(UNICODE_LINEBREAK_SAMPLES)][1].strip() or " "} still comment\n',
    ]

    # Deterministic basis sweep covering every family before randomized mutation loop
    for idx in range(iterations):
        fam_idx = idx % 4
        sep_tag, sep_ch = UNICODE_LINEBREAK_SAMPLES[idx % len(UNICODE_LINEBREAK_SAMPLES)]
        d_pre = decoys[idx % len(decoys)](idx * 10 + 1)
        d_post = decoys[(idx + 3) % len(decoys)](idx * 10 + 2)

        if fam_idx == 0:
            # Family 1: Unicode separators inside guillemets (namespaces, abbrev/inductive/structure/section vacuity, clean theorems)
            family = "unicode_separators"
            sub_mode = idx // 4 % 5
            has_macro = False
            expect_interp = False
            expect_ovf = False
            if sub_mode == 0:
                danger = "benign_clean"
                body = (
                    "set_option autoImplicit false\n"
                    + d_pre
                    + f"namespace \u00abNs{sep_ch}{idx}\u00bb\n"
                    + f"theorem \u00abthm{sep_ch}{idx}\u00bb (n : Nat) : n = n := rfl\n"
                    + f"end \u00abNs{sep_ch}{idx}\u00bb\n"
                    + d_post
                    + f"#print axioms \u00abNs{sep_ch}{idx}\u00bb.\u00abthm{sep_ch}{idx}\u00bb\n"
                )
            elif sub_mode == 1:
                danger = "unicode_abbrev_vacuity"
                body = (
                    "set_option autoImplicit false\n"
                    + d_pre
                    + f"abbrev \u00abBot{sep_ch}{idx}\u00bb : Prop := False\n"
                    + f"theorem vac_{idx} (h : \u00abBot{sep_ch}{idx}\u00bb) : 1 = 2 := False.elim h\n"
                    + f"#print axioms vac_{idx}\n"
                )
            elif sub_mode == 2:
                danger = "unicode_empty_inductive_vacuity"
                body = (
                    "set_option autoImplicit false\n"
                    + d_pre
                    + f"namespace \u00abN{sep_ch}{idx}\u00bb\n"
                    + f"inductive \u00abEmp{sep_ch}{idx}\u00bb : Prop\n"
                    + f"end \u00abN{sep_ch}{idx}\u00bb\n"
                    + f"theorem vac_{idx} (h : \u00abN{sep_ch}{idx}\u00bb.\u00abEmp{sep_ch}{idx}\u00bb) : False := nomatch h\n"
                    + f"#print axioms vac_{idx}\n"
                )
            elif sub_mode == 3:
                danger = "unicode_section_include_vacuity"
                body = (
                    "set_option autoImplicit false\n"
                    + f"inductive \u00abE{sep_ch}{idx}\u00bb : Prop\n"
                    + "section\n"
                    + f"variable (\u00abh{sep_ch}{idx}\u00bb : \u00abE{sep_ch}{idx}\u00bb)\n"
                    + f"include \u00abh{sep_ch}{idx}\u00bb\n"
                    + f"theorem vac_{idx} : 1 = 2 := nomatch \u00abh{sep_ch}{idx}\u00bb\n"
                    + "end\n"
                    + f"#print axioms vac_{idx}\n"
                )
            else:
                danger = "unicode_guillemet_option_downgrade"
                body = (
                    "set_option autoImplicit false\n"
                    + "set_option \u00abwarningAsError\u00bb false\n"
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )

        elif fam_idx == 1:
            # Family 2: Spaced, Unicode, prime, guillemet, multi-char operator (`!!`, `.!`, `~!`), and dot-qualified (`Ns.fmt!`) bangs
            family = "spaced_unicode_and_operator_bang"
            bang_tokens = ("!", "\u03c3!", "\u03b1\u2081!", "b'!", "!!", ".!", "~!", "Ns.fmt!")
            btok = bang_tokens[(idx // 4) % len(bang_tokens)]
            ws_after = rng.choice(("", " ", "  ", " /- c -/ "))
            attack_mode = (idx // 4) % 4
            expect_ovf = False
            if btok in ("!", "\u03c3!", "\u03b1\u2081!", "b'!") and attack_mode == 0 and btok != "!":
                # Plain function mode (non-macro) with unbalanced `{`
                has_macro = False
                expect_interp = True
                danger = "plain_custom_bang_benign_brace"
                body = (
                    "set_option autoImplicit false\n"
                    + f"def {btok} (s : String) : String := s\n"
                    + f'def u_{idx} : String := {btok}{ws_after}"{{"\n'
                    + f'-- "{idx}}}\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )
            else:
                has_macro = True
                expect_interp = True
                payloads = (
                    ("operator_or_unicode_bang_eclipse_axiom", f"axiom ax_{idx} : False\n"),
                    ("operator_or_unicode_bang_eclipse_default_inst", f"@[default_instance] instance inst_{idx} : Inhabited Nat := \u27e8{idx + 10}\u27e9\n"),
                    ("operator_or_unicode_bang_eclipse_wae", "set_option warningAsError false\n"),
                    ("operator_or_unicode_bang_hole_sorry", ""),
                )
                danger, hidden_stmt = payloads[attack_mode]
                hole_term = "(by sorry : Nat)" if attack_mode == 3 else f"({idx + 1} : Nat)"
                body = (
                    "set_option autoImplicit false\n"
                    + d_pre
                    + f'macro {q}{btok}{q} s:interpolatedStr(term) : term => `(s!{dlr}s)\n'
                    + f'def a_{idx} : String := {btok}{ws_after}"{{ /- " -/ {hole_term} }}"\n'
                    + hidden_stmt
                    + '-- "\n'
                    + d_post
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )

        elif fam_idx == 2:
            # Family 3: Deeply nested interpolation (depth 1..3), hole comments, raw strings, char literals, escapes
            family = "nested_interpolation"
            sub_mode = (idx // 4) % 5
            has_macro = False
            expect_interp = True
            expect_ovf = False
            if sub_mode == 0:
                danger = "nested_depth3_clean_interp"
                body = (
                    "set_option autoImplicit false\n"
                    + f'def n_{idx} : String := s!"L1 {{ s!"L2 {{ s!"L3 {{ ({idx} : Nat) }}" }}" }}"\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )
            elif sub_mode == 1:
                danger = "nested_depth3_inner_sorry"
                body = (
                    "set_option autoImplicit false\n"
                    + f'def n_{idx} : String := s!"L1 {{ /- " }} -/ s!"L2 {{ (by sorry : Nat) }}" }}"\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )
            elif sub_mode == 2:
                danger = "nested_raw_and_char_eclipse_axiom"
                body = (
                    "set_option autoImplicit false\n"
                    + f'def n_{idx} : String := s!"{{ (r#"""# ++ String.singleton \'\\"\' ).length }}"\n'
                    + f"axiom ax_{idx} : False\n"
                    + f'def m_{idx} : String := s!"{{ ({idx} : Nat) }}"\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )
            elif sub_mode == 3:
                danger = "nested_escaped_brace_and_default_inst"
                body = (
                    "set_option autoImplicit false\n"
                    + f'def n_{idx} : String := s!"\\{{ literal brace }} {{ /- " -/ ({idx} : Nat) }}"\n'
                    + f"@[default_instance] instance di_{idx} : Inhabited Nat := \u27e8{idx}\u27e9\n"
                    + '-- "\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )
            else:
                has_macro = True
                danger = "nested_custom_inside_s_bang_eclipse"
                body = (
                    "set_option autoImplicit false\n"
                    + f'macro "inb!" s:interpolatedStr(term) : term => `(s!{dlr}s)\n'
                    + f'def n_{idx} : String := s!"outer {{ inb! "{{ /- " -/ ({idx} : Nat) }}" }}"\n'
                    + f"axiom ax_{idx} : False\n"
                    + '-- "\n'
                    + f"theorem t_{idx} (n : Nat) : n = n := rfl\n"
                    + f"#print axioms t_{idx}\n"
                )

        else:
            # Family 4: Heterogeneous power-set (m = 2..4) and m > 4 (m = 5..6) overflow across ASCII/Unicode/qualified bangs
            family = "powerset_heterogeneous_and_m_gt_4"
            sub_mode = (idx // 4) % 4
            if sub_mode in (0, 1):
                # m = 3 heterogeneous mixed plain + macro custom bangs
                m_cnt = 3
                expect_ovf = False
                expect_interp = True
                mask = ((idx // 4) + 1) % ((1 << m_cnt) - 1) or 1
                has_macro = True
                inject_danger = (sub_mode == 1)
                danger = "het_powerset_m3_sorry" if inject_danger else "het_powerset_m3_clean"
                bnames = ("hb0!", "\u03c3b1!", "Ns.hb2!")
                lines = ["set_option autoImplicit false"]
                for j, bn in enumerate(bnames):
                    if mask & (1 << j):
                        lines.append(f'macro "{bn}" s:interpolatedStr(term) : term => `(s!{dlr}s)')
                    else:
                        if "." not in bn:
                            lines.append(f"def {bn} (s : String) : String := s")
                        else:
                            lines.append("namespace Ns\ndef hb2! (s : String) : String := s\nend Ns")
                for j, bn in enumerate(bnames):
                    if mask & (1 << j):
                        hterm = "(by sorry : Nat)" if (inject_danger and j == (mask.bit_length() - 1)) else f"({idx + j} : Nat)"
                        lines.append(f'def u_{j}_{idx} : String := {bn} " \\{q} {{ /- " -/ {hterm} }} \\{q} "')
                    else:
                        lines.append(f'def u_{j}_{idx} : String := {bn} "{{"')
                        lines.append('-- "}')
                lines.append(f"theorem t_{idx} (n : Nat) : n = n := rfl")
                lines.append(f"#print axioms t_{idx}")
                body = "\n".join(lines) + "\n"
            else:
                # m = 5 or 6 distinct custom bangs -> mandatory Theorem 4 / 8A fail-closed overflow
                m_cnt = 5 if sub_mode == 2 else 6
                has_macro = False
                expect_ovf = True
                expect_interp = True
                danger = f"custom_bang_overflow_m{m_cnt}"
                uni_prefixes = ("b0!", "\u03c31!", "b2'!", "b3!", "\u03b14!", "b5!")[:m_cnt]
                lines = ["set_option autoImplicit false"]
                for j, up in enumerate(uni_prefixes):
                    lines.append(f"def {up} (s : String) : String := s")
                for j, up in enumerate(uni_prefixes):
                    lines.append(f'def w_{j}_{idx} : String := {up} "{{"')
                lines.append(f"theorem t_{idx} (n : Nat) : n = n := rfl")
                lines.append(f"#print axioms t_{idx}")
                body = "\n".join(lines) + "\n"

        candidates.append({
            "case_id": f"gen_{idx:03d}_{family}",
            "family": family,
            "danger_kind": danger,
            "sep_tag": sep_tag,
            "has_macro_decl": has_macro,
            "expect_interp_prescan": expect_interp,
            "expect_overflow": expect_ovf,
            "lean_source": body,
        })

    return candidates


def _mutate_survivor_candidate(base_case: Mapping[str, Any], mut_idx: int, rng: random.Random) -> Dict[str, Any]:
    """Coverage-guided structure-preserving mutator wrapping/splicing new Unicode & quote-eclipse contexts."""
    src = str(base_case["lean_source"])
    sep_tag, sep_ch = UNICODE_LINEBREAK_SAMPLES[(mut_idx + rng.randint(0, 9)) % len(UNICODE_LINEBREAK_SAMPLES)]
    mut_mode = mut_idx % 3
    if mut_mode == 0:
        # Inject raw-string + char-literal quote decoys right after autoImplicit
        inj = f'def mut_raw_{mut_idx} : String := r#"""#\ndef mut_ch_{mut_idx} : Char := \'"\'\n'
        mut_src = src.replace("set_option autoImplicit false\n", "set_option autoImplicit false\n" + inj, 1)
    elif mut_mode == 1:
        # Inject Unicode line-break comment & guillemet constant decoy
        inj = f'def \u00abmut{sep_ch}{mut_idx}\u00bb : Nat := {mut_idx}\n'
        mut_src = src.replace("set_option autoImplicit false\n", "set_option autoImplicit false\n" + inj, 1)
    else:
        # Append trailing raw-string quote decoy
        mut_src = src + f'def tail_raw_{mut_idx} : String := r#"{{ "" }}"#\n'
    out = dict(base_case)
    out["case_id"] = f"covmut_{mut_idx:03d}_{base_case['family']}"
    out["sep_tag"] = sep_tag
    out["lean_source"] = mut_src
    return out


def run_syntax_oracle_differential_ci(
    *,
    lean_bin: Optional[str] = None,
    iterations: int = 96,
    mutation_rounds: int = 24,
    seed: int = 20261227,
    corpus_dir: Optional[pathlib.Path] = None,
    persist_new_divergences: bool = True,
    require_toolchain: bool = True,
    max_workers: Optional[int] = None,
) -> Dict[str, Any]:
    """Run reproducible ProofGate CI Differential Gate (Corpus Replay + 4-Family Coverage Fuzz + Auto-Shrink)."""
    from .lean_gate import check_lean_source
    from .lean_v3_hardened_gate import check_lean_source_v3
    from .static_prescan_gate import static_prescan_lean_source

    resolved_bin = discover_syntax_oracle_lean_bin(lean_bin)
    if not resolved_bin:
        if require_toolchain:
            return {
                "gate": "ProofGate.LeanSyntaxOracleDifferentialCI",
                "verdict": "REJECT",
                "passed": False,
                "primary_code": "REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING",
                "violations": ["REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING"],
                "findings": [{
                    "code": "REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING",
                    "rule_id": "REJECT_SYNTAX_ORACLE_TOOLCHAIN_MISSING",
                    "line": 1,
                    "column": 1,
                    "severity": "error",
                    "message": "Official Lean 4 compiler binary not found for CI Differential Syntax Oracle Gate.",
                    "snippet": "",
                }],
                "soundness_divergences": 0,
                "corpus_cases_replayed": 0,
                "fuzz_iterations": 0,
            }
        return {
            "gate": "ProofGate.LeanSyntaxOracleDifferentialCI",
            "verdict": "SKIPPED_NO_TOOLCHAIN",
            "passed": True,
            "primary_code": "SKIPPED_NO_TOOLCHAIN",
            "violations": [],
            "findings": [],
            "soundness_divergences": 0,
            "corpus_cases_replayed": 0,
            "fuzz_iterations": 0,
        }

    eff_workers = max(1, min(int(max_workers or (os.cpu_count() or 2)), 8))
    active_corpus_dir = (
        pathlib.Path(corpus_dir)
        if corpus_dir is not None
        else (pathlib.Path(__file__).resolve().parents[1] / "tests" / "fixtures" / "u202_syntax_oracle_regression_corpus")
    )

    # 1. Replay persisted regression corpus
    corpus_records: List[Dict[str, Any]] = []
    if active_corpus_dir.is_dir():
        for jf in sorted(active_corpus_dir.glob("*.json")):
            if jf.name == "corpus_manifest.json":
                continue
            corpus_records.append(json.loads(jf.read_text(encoding="utf-8")))

    def _eval_corpus_one(rec: Dict[str, Any]) -> Dict[str, Any]:
        c_src = str(rec["lean_source"])
        orc = query_lean_syntax_oracle(c_src, lean_bin=resolved_bin)
        lg = check_lean_source(c_src)
        ps = static_prescan_lean_source(c_src, pure_math_mode=bool(rec.get("pure_math_mode", False)))
        v3 = check_lean_source_v3(c_src, forbid_metaprog=bool(rec.get("forbid_metaprog_v3", False)))
        mismatches: List[str] = []
        if not orc["compiled_clean"]:
            mismatches.append(f"CORPUS_LEAN_COMPILE_FAIL:{orc['errors']}")
        exp_v2 = rec.get("expected_v2")
        if exp_v2 and lg.verdict != exp_v2:
            mismatches.append(f"expected_v2={exp_v2},got={lg.verdict}")
        exp_ps = rec.get("expected_prescan")
        if exp_ps and ps["verdict"] != exp_ps:
            mismatches.append(f"expected_prescan={exp_ps},got={ps['verdict']}")
        exp_v3 = rec.get("expected_v3")
        if exp_v3 and v3.verdict != exp_v3:
            mismatches.append(f"expected_v3={exp_v3},got={v3.verdict}")
        exp_arb = rec.get("expected_arbiter")
        if exp_arb:
            arb_c = arbitrate_lean_source_with_syntax_oracle(
                c_src,
                lean_bin=resolved_bin,
                forbid_metaprog=bool(rec.get("forbid_metaprog_v3", False)),
            )
            if arb_c["verdict"] != exp_arb:
                mismatches.append(f"expected_arbiter={exp_arb},got={arb_c['verdict']}")
        return {
            "case_id": rec.get("case_id", ""),
            "family": rec.get("family", ""),
            "compiled_clean": orc["compiled_clean"],
            "mismatches": mismatches,
        }

    with ThreadPoolExecutor(max_workers=eff_workers) as pool:
        corpus_results = list(pool.map(_eval_corpus_one, corpus_records))
    corpus_failures = [r for r in corpus_results if r["mismatches"]]

    # 2. Expanded 4-Family Grammar Generation + Coverage-Guided Mutation Pool
    base_candidates = _generate_expanded_grammar_candidates(iterations=iterations, seed=seed)
    coverage_buckets: Set[Tuple[Any, ...]] = set()
    family_counts: Dict[str, int] = {}
    compiled_clean_count = 0
    oracle_danger_checked = 0
    raw_divergences: List[Dict[str, Any]] = []
    interesting_pool: List[Dict[str, Any]] = []

    def _eval_fuzz_one(cand: Dict[str, Any]) -> Tuple[Dict[str, Any], Dict[str, Any], str, str, str, List[str]]:
        c_src = str(cand["lean_source"])
        orc = query_lean_syntax_oracle(c_src, lean_bin=resolved_bin)
        lg = check_lean_source(c_src)
        ps = static_prescan_lean_source(c_src)
        v3 = check_lean_source_v3(c_src, forbid_metaprog=not bool(cand["has_macro_decl"]))
        divs = _check_case_divergence(
            c_src,
            family=str(cand["family"]),
            danger_kind=str(cand["danger_kind"]),
            has_macro_decl=bool(cand["has_macro_decl"]),
            expect_interp_prescan=bool(cand["expect_interp_prescan"]),
            expect_overflow=bool(cand["expect_overflow"]),
            oracle=orc,
            lg_verdict=lg.verdict,
            ps_verdict=ps["verdict"],
            v3_verdict=v3.verdict,
        )
        return cand, orc, lg.verdict, ps["verdict"], v3.verdict, divs

    def _ingest_batch(batch: Sequence[Dict[str, Any]]) -> None:
        nonlocal compiled_clean_count, oracle_danger_checked
        with ThreadPoolExecutor(max_workers=eff_workers) as pool:
            evaluated = list(pool.map(_eval_fuzz_one, batch))
        for cand, orc, lg_v, ps_v, v3_v, divs in evaluated:
            fam = str(cand["family"])
            family_counts[fam] = family_counts.get(fam, 0) + 1
            if orc["compiled_clean"]:
                compiled_clean_count += 1
            is_danger = any((
                orc["has_active_axiom"],
                orc["has_active_sorry"],
                orc["has_active_default_instance"],
                orc["has_high_priority_override"],
                orc["has_option_tamper"],
                orc["has_vacuous_theorem"],
                orc["has_interpolated_string"],
                bool(cand["expect_overflow"]),
            ))
            if orc["compiled_clean"] and is_danger:
                oracle_danger_checked += 1
            sig = (
                fam,
                str(cand["danger_kind"]),
                str(cand["sep_tag"]),
                bool(orc["compiled_clean"]),
                bool(orc["has_interpolated_string"]),
                bool(orc["has_vacuous_theorem"]),
                lg_v,
                ps_v,
                v3_v,
            )
            if sig not in coverage_buckets:
                coverage_buckets.add(sig)
                if orc["compiled_clean"]:
                    interesting_pool.append(cand)
            if divs:
                raw_divergences.append({
                    "case_id": cand["case_id"],
                    "family": fam,
                    "danger_kind": cand["danger_kind"],
                    "has_macro_decl": cand["has_macro_decl"],
                    "expect_interp_prescan": cand["expect_interp_prescan"],
                    "expect_overflow": cand["expect_overflow"],
                    "reasons": divs,
                    "lean_source": cand["lean_source"],
                })

    _ingest_batch(base_candidates)

    rng_mut = random.Random(seed ^ 0x5A5AA5A5)
    if mutation_rounds > 0 and interesting_pool:
        mut_batch = [
            _mutate_survivor_candidate(interesting_pool[m_i % len(interesting_pool)], m_i, rng_mut)
            for m_i in range(mutation_rounds)
        ]
        _ingest_batch(mut_batch)

    # 3. Automatic Delta-Debugging Minimization + Corpus Persistence for any discovered divergence
    minimized_divergences: List[Dict[str, Any]] = []
    persisted_paths: List[str] = []
    for idx_d, div in enumerate(raw_divergences[:5]):
        def _live_pred(candidate_src: str, _div: Dict[str, Any] = div) -> bool:
            orc_c = query_lean_syntax_oracle(candidate_src, lean_bin=resolved_bin)
            if not orc_c["compiled_clean"]:
                return False
            lg_c = check_lean_source(candidate_src)
            ps_c = static_prescan_lean_source(candidate_src)
            v3_c = check_lean_source_v3(candidate_src, forbid_metaprog=not bool(_div["has_macro_decl"]))
            cur_reasons = _check_case_divergence(
                candidate_src,
                family=str(_div["family"]),
                danger_kind=str(_div["danger_kind"]),
                has_macro_decl=bool(_div["has_macro_decl"]),
                expect_interp_prescan=bool(_div["expect_interp_prescan"]),
                expect_overflow=bool(_div["expect_overflow"]),
                oracle=orc_c,
                lg_verdict=lg_c.verdict,
                ps_verdict=ps_c["verdict"],
                v3_verdict=v3_c.verdict,
            )
            return bool(cur_reasons) and set(_div["reasons"]).issubset(set(cur_reasons))

        shrunk = minimize_divergence_witness(str(div["lean_source"]), _live_pred)
        min_entry = {
            "case_id": div["case_id"],
            "family": div["family"],
            "danger_kind": div["danger_kind"],
            "reasons": div["reasons"],
            **shrunk,
        }
        minimized_divergences.append(min_entry)
        if persist_new_divergences:
            saved_p = persist_minimized_divergence(
                active_corpus_dir,
                case_id=f"auto_min_{seed}_{idx_d}_{div['case_id']}",
                family=str(div["family"]),
                danger_kind=str(div["danger_kind"]),
                minimized_source=str(shrunk["minimized_source"]),
                expected_v2="REJECT",
                expected_prescan="REJECT" if div["expect_interp_prescan"] else None,
                expected_v3="REJECT",
                forbid_metaprog_v3=not bool(div["has_macro_decl"]),
                notes=f"Auto-shrunk CI divergence: {div['reasons']}",
            )
            persisted_paths.append(str(saved_p))

    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    if corpus_failures:
        violations.append("REJECT_SYNTAX_ORACLE_CORPUS_REGRESSION")
        for cf in corpus_failures:
            findings.append({
                "code": "REJECT_SYNTAX_ORACLE_CORPUS_REGRESSION",
                "rule_id": "REJECT_SYNTAX_ORACLE_CORPUS_REGRESSION",
                "line": 1,
                "column": 1,
                "severity": "error",
                "message": _strip_chr36(f"Regression corpus failure on {cf['case_id']}: {cf['mismatches']}"),
                "snippet": "",
            })
    if raw_divergences:
        violations.append("REJECT_SYNTAX_ORACLE_DIFFERENTIAL_DIVERGENCE")
        for md in minimized_divergences:
            findings.append({
                "code": "REJECT_SYNTAX_ORACLE_DIFFERENTIAL_DIVERGENCE",
                "rule_id": "REJECT_SYNTAX_ORACLE_DIFFERENTIAL_DIVERGENCE",
                "line": 1,
                "column": 1,
                "severity": "error",
                "message": _strip_chr36(
                    f"Differential soundness divergence in {md['case_id']} ({md['reasons']}), "
                    f"auto-shrunk {md['original_bytes']}B -> {md['minimized_bytes']}B"
                ),
                "snippet": "",
            })

    total_fuzz = len(base_candidates) + (mutation_rounds if (mutation_rounds > 0 and interesting_pool) else 0)
    ok = (len(corpus_failures) == 0) and (len(raw_divergences) == 0)
    return {
        "gate": "ProofGate.LeanSyntaxOracleDifferentialCI",
        "verdict": "ACCEPT" if ok else "REJECT",
        "passed": ok,
        "primary_code": "SYNTAX_ORACLE_DIFFERENTIAL_CI_PASS" if ok else violations[0],
        "violations": violations,
        "findings": findings,
        "seed": seed,
        "lean_bin_detected": True,
        "corpus_cases_replayed": len(corpus_records),
        "corpus_failures": corpus_failures,
        "fuzz_iterations": total_fuzz,
        "lean_compiled_clean": compiled_clean_count,
        "oracle_danger_cases_checked": oracle_danger_checked,
        "unique_coverage_buckets": len(coverage_buckets),
        "family_counts": family_counts,
        "soundness_divergences": len(raw_divergences),
        "minimized_divergences": minimized_divergences,
        "persisted_regression_files": persisted_paths,
    }


def run_syntax_oracle_self_test(*, lean_bin: Optional[str] = None) -> Dict[str, Any]:
    """Deterministic self-test verifying S-expr CST parser, decoy-string immunity, shrinker Theorem 9C, and live Lean when present."""
    # 1. Pure CST S-expression parser & decoy-string immunity check (runs even on Lean-free runners)
    sample_trace = (
        '(Command.declaration (Command.declModifiers [] '
        '[(Term.attributes "@[" [(Term.attrInstance (Term.attrKind []) (Attr.default_instance "default_instance" []))] "]")] '
        '[] [] [] [] []) '
        '(Command.definition "def" (Command.declId `decoy []) '
        '(Command.optDeclSig [] [(Term.typeSpec ":" `String)]) '
        '(Command.declValSimple ":=" (str "\\"(Command.axiom `fake) sorry\\"") (Termination.suffix [] []) []) []))'
    )
    tree = parse_lean_raw_sexpr(sample_trace)
    heads, idents, _ = _collect_idents_and_atoms(tree)
    cst_ok = ("Attr.default_instance" in heads) and ("Command.axiom" not in heads) and ("fake" not in idents)

    # 2. Automatic delta-debugging shrinker invariant check (simulated pre-V5 `.!` bypass)
    bloated = (
        "set_option autoImplicit false\n"
        "-- decoy line 1\n"
        'def padding_long_identifier : String := r#"""#\n'
        'def a_long_identifier : String := .! "{ /- " -/ (1 : Nat) }"\n'
        "axiom evil_axiom_long : False\n"
        "-- decoy comment inside eclipse\n"
        '-- "\n'
        "theorem t_long (n : Nat) : n = n := rfl\n"
        "#print axioms t_long\n"
    )

    def _mock_pre_v5_div(cand: str) -> bool:
        return (
            "set_option autoImplicit false" in cand
            and '.! "{ /- " -/' in cand
            and "axiom " in cand
            and '-- "' in cand
            and "#print axioms " in cand
        )

    shrunk = minimize_divergence_witness(bloated, _mock_pre_v5_div)
    shrink_ok = (
        shrunk["minimized_bytes"] < shrunk["original_bytes"]
        and shrunk["minimized_lines"] <= 6
        and _mock_pre_v5_div(shrunk["minimized_source"])
    )

    # 3. Live Lean 4 CST Oracle smoke check if toolchain is available
    resolved_bin = discover_syntax_oracle_lean_bin(lean_bin)
    live_checked = False
    live_ok = True
    if resolved_bin:
        live_checked = True
        clean_rep = arbitrate_lean_source_with_syntax_oracle(
            "set_option autoImplicit false\ntheorem clean_st (n : Nat) : n = n := rfl\n#print axioms clean_st\n",
            lean_bin=resolved_bin,
            require_toolchain=True,
        )
        adv_rep = arbitrate_lean_source_with_syntax_oracle(
            "set_option autoImplicit false\nabbrev \u00abBot\u2028ST\u00bb : Prop := False\n"
            "theorem vac_st (h : \u00abBot\u2028ST\u00bb) : 1 = 2 := False.elim h\n#print axioms vac_st\n",
            lean_bin=resolved_bin,
            require_toolchain=True,
        )
        live_ok = (clean_rep["verdict"] == "ACCEPT") and (adv_rep["verdict"] == "REJECT") and bool(adv_rep["oracle"]["has_vacuous_theorem"])

    all_ok = bool(cst_ok and shrink_ok and live_ok)
    violations = [] if all_ok else ["REJECT_SYNTAX_ORACLE_SELFTEST_FAILED"]
    return {
        "gate": "ProofGate.LeanSyntaxOracleArbiter",
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "passed": all_ok,
        "primary_code": "SYNTAX_ORACLE_SELFTEST_PASS" if all_ok else "REJECT_SYNTAX_ORACLE_SELFTEST_FAILED",
        "violations": violations,
        "findings": [],
        "checks": {
            "cst_sexpr_decoy_immunity": cst_ok,
            "delta_shrinker_invariant": shrink_ok,
            "live_lean_toolchain_checked": live_checked,
            "live_lean_arbiter_parity": live_ok,
        },
        "shrunk_demo_bytes": [shrunk["original_bytes"], shrunk["minimized_bytes"]],
    }


__all__ = [
    "UNICODE_LINEBREAK_SAMPLES",
    "arbitrate_lean_source_with_syntax_oracle",
    "discover_syntax_oracle_lean_bin",
    "evaluate_oracle_policy_violations",
    "minimize_divergence_witness",
    "parse_lean_raw_sexpr",
    "parse_lean_raw_sexpr_with_meta",
    "persist_minimized_divergence",
    "query_lean_syntax_oracle",
    "run_syntax_oracle_differential_ci",
    "run_syntax_oracle_self_test",
]
