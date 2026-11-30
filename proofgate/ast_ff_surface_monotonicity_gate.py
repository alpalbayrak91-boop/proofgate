"""ProofGate AST Fast-Forward & Auto-Publish Surface Monotonicity Gate (PG-AST-FFSM v1.0.0).

Closes the structural blind spots uncovered during EYLEM-623-11301350:
  - R1: Monotonic CLI subcommand and option preservation across merges (proofgate/cli.py).
  - R2: Monotonic Action-Runner symbol, mode, and action.yml input preservation.
  - R3: Static test-suite companion module import resolution (including try/except ImportError
        disjunctive fallback chains) and stdlib unittest discovery hygiene.
  - R4: Order-2 Frobenius Vendi structural diversity (VS_2 in bps) over CLI handler AST bigrams.
  - R5: Regex control-byte corruption guard (catches ASCII 0x08 backspace word-boundary bugs).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import pathlib
import subprocess
import sys
from collections import Counter
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

GATE_ID = "PG-AST-FFSM-v1.0.0"
CTRL_BYTES_FORBIDDEN = frozenset(set(range(0, 9)) | {11, 12} | set(range(14, 32)))
REGEX_FUNCS = frozenset({"compile", "search", "match", "fullmatch", "findall", "sub", "split"})
IMPORT_EXC_NAMES = frozenset({"ImportError", "ModuleNotFoundError", "Exception", "BaseException"})


def _canonical_sha256(payload: Dict[str, Any]) -> str:
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _ast_bigram_unit_vec(func_node: ast.AST) -> Dict[Tuple[str, str], float]:
    counts: Counter[Tuple[str, str]] = Counter()
    for parent in ast.walk(func_node):
        p_name = type(parent).__name__
        for child in ast.iter_child_nodes(parent):
            counts[(p_name, type(child).__name__)] += 1
    if not counts:
        return {("EMPTY", "EMPTY"): 1.0}
    norm = math.sqrt(sum(float(v) * float(v) for v in counts.values()))
    if norm <= 0.0:
        return {("EMPTY", "EMPTY"): 1.0}
    return {k: float(v) / norm for k, v in counts.items()}


def compute_handler_vendi_vs2_bps(handler_nodes: Sequence[ast.AST]) -> int:
    n = len(handler_nodes)
    if n == 0:
        return 0
    if n == 1:
        return 10000
    vecs = [_ast_bigram_unit_vec(node) for node in handler_nodes]
    frob_sq = 0.0
    for i in range(n):
        vi = vecs[i]
        for j in range(n):
            if i == j:
                k_ij = 1.0
            else:
                vj = vecs[j]
                if len(vi) <= len(vj):
                    k_ij = sum(val * vj.get(key, 0.0) for key, val in vi.items())
                else:
                    k_ij = sum(val * vi.get(key, 0.0) for key, val in vj.items())
            frob_sq += k_ij * k_ij
    if frob_sq <= 0.0:
        return 10000
    vs2 = (float(n) * float(n)) / frob_sq
    return int(round(10000.0 * vs2))


def extract_cli_surface(cli_source: str) -> Dict[str, Any]:
    tree = ast.parse(cli_source)
    subcommands: Set[str] = set()
    var_to_subcmd: Dict[str, List[str]] = {}
    options_by_subcommand: Dict[str, Set[str]] = {}
    global_options: Set[str] = set()
    handler_nodes: List[ast.AST] = []
    handler_names: List[str] = []

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name.startswith(("_cmd_", "cmd_", "run_")) or node.name == "main":
                handler_nodes.append(node)
                handler_names.append(node.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Call):
            call = node.value
            if isinstance(call.func, ast.Attribute) and call.func.attr == "add_parser":
                names: List[str] = []
                if call.args and isinstance(call.args[0], ast.Constant) and isinstance(call.args[0].value, str):
                    names.append(call.args[0].value)
                for kw in call.keywords:
                    if kw.arg == "aliases" and isinstance(kw.value, (ast.List, ast.Tuple, ast.Set)):
                        for elt in kw.value.elts:
                            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                names.append(elt.value)
                for nm in names:
                    subcommands.add(nm)
                    options_by_subcommand.setdefault(nm, set())
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name) and names:
                        var_to_subcmd[tgt.id] = names
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if node.func.attr == "add_parser":
                if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                    nm = node.args[0].value
                    subcommands.add(nm)
                    options_by_subcommand.setdefault(nm, set())
                for kw in node.keywords:
                    if kw.arg == "aliases" and isinstance(kw.value, (ast.List, ast.Tuple, ast.Set)):
                        for elt in kw.value.elts:
                            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                subcommands.add(elt.value)
                                options_by_subcommand.setdefault(elt.value, set())

    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "add_argument":
            flags = [
                arg.value
                for arg in node.args
                if isinstance(arg, ast.Constant) and isinstance(arg.value, str) and arg.value.startswith("-")
            ]
            if not flags:
                continue
            owner = node.func.value
            if isinstance(owner, ast.Name) and owner.id in var_to_subcmd:
                for cmd_name in var_to_subcmd[owner.id]:
                    options_by_subcommand.setdefault(cmd_name, set()).update(flags)
            else:
                global_options.update(flags)

    return {
        "subcommands": sorted(subcommands),
        "global_options": sorted(global_options),
        "options_by_subcommand": {k: sorted(v) for k, v in sorted(options_by_subcommand.items())},
        "handler_count": len(handler_nodes),
        "handler_names": sorted(handler_names),
        "vendi_vs2_bps": compute_handler_vendi_vs2_bps(handler_nodes),
    }


def _extract_string_set_expr(expr: ast.AST) -> Set[str]:
    out: Set[str] = set()
    if isinstance(expr, (ast.Set, ast.List, ast.Tuple)):
        for elt in expr.elts:
            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                out.add(elt.value)
    elif isinstance(expr, ast.Call) and expr.args:
        for arg in expr.args:
            out.update(_extract_string_set_expr(arg))
    return out


def _parse_action_yml_inputs(action_yml_source: str) -> Set[str]:
    inputs: Set[str] = set()
    in_inputs = False
    inputs_indent: Optional[int] = None
    child_indent: Optional[int] = None
    for raw_line in action_yml_source.splitlines():
        stripped = raw_line.split("#", 1)[0].rstrip()
        if not stripped.strip():
            continue
        indent = len(stripped) - len(stripped.lstrip(" "))
        token = stripped.strip()
        if not in_inputs:
            if token == "inputs:":
                in_inputs = True
                inputs_indent = indent
            continue
        assert inputs_indent is not None
        if indent <= inputs_indent:
            in_inputs = False
            continue
        if token.endswith(":"):
            key = token[:-1].strip().strip("'").strip('"')
            if child_indent is None:
                child_indent = indent
            if indent == child_indent and key:
                inputs.add(key)
    return inputs


def extract_action_surface(action_runner_source: str, action_yml_source: str = "") -> Dict[str, Any]:
    tree = ast.parse(action_runner_source)
    exported_symbols: Set[str] = set()
    allowed_modes: Set[str] = set()
    sarif_modes: Set[str] = set()

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            exported_symbols.add(node.name)
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    exported_symbols.add(tgt.id)
                    if tgt.id == "ALLOWED_ACTION_MODES":
                        allowed_modes.update(_extract_string_set_expr(node.value))
                    elif tgt.id == "SARIF_OUT_MODES":
                        sarif_modes.update(_extract_string_set_expr(node.value))
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            exported_symbols.add(node.target.id)
            if node.value is not None:
                if node.target.id == "ALLOWED_ACTION_MODES":
                    allowed_modes.update(_extract_string_set_expr(node.value))
                elif node.target.id == "SARIF_OUT_MODES":
                    sarif_modes.update(_extract_string_set_expr(node.value))

    action_inputs = _parse_action_yml_inputs(action_yml_source) if action_yml_source else set()
    return {
        "exported_symbols": sorted(exported_symbols),
        "allowed_modes": sorted(allowed_modes),
        "sarif_modes": sorted(sarif_modes),
        "action_inputs": sorted(action_inputs),
    }


def scan_control_byte_regex_corruption(py_source: str, filename: str = "<memory>") -> List[Dict[str, Any]]:
    tree = ast.parse(py_source)
    findings: List[Dict[str, Any]] = []

    def _check_str(val: str, lineno: int, context: str) -> None:
        bad_ords = sorted({ord(ch) for ch in val if ord(ch) in CTRL_BYTES_FORBIDDEN})
        if bad_ords:
            findings.append({
                "code": "PG-FFSM-R5-CTRL-BYTE-REGEX",
                "file": filename,
                "line": lineno,
                "context": context,
                "control_bytes": bad_ords,
            })

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            is_re_call = (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id in {"re", "regex"}
                and node.func.attr in REGEX_FUNCS
            ) or (isinstance(node.func, ast.Name) and node.func.id in REGEX_FUNCS)
            if is_re_call and node.args:
                pat = node.args[0]
                if isinstance(pat, ast.Constant) and isinstance(pat.value, str):
                    _check_str(pat.value, getattr(node, "lineno", 0), "re_call")
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and (tgt.id.endswith("_RE") or "REGEX" in tgt.id.upper()):
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                        _check_str(node.value.value, getattr(node, "lineno", 0), tgt.id)
    return findings


def _stmt_direct_internal_imports(stmt: ast.AST) -> List[str]:
    found: List[str] = []
    if isinstance(stmt, ast.Import):
        for alias in stmt.names:
            root_pkg = alias.name.split(".", 1)[0]
            if root_pkg in {"proofgate", "vitrin"} and "." in alias.name:
                found.append(alias.name)
    elif isinstance(stmt, ast.ImportFrom) and stmt.level == 0 and stmt.module:
        root_pkg = stmt.module.split(".", 1)[0]
        if root_pkg in {"proofgate", "vitrin"}:
            if "." in stmt.module:
                found.append(stmt.module)
            else:
                for alias in stmt.names:
                    if alias.name != "*":
                        found.append(f"{stmt.module}.{alias.name}")
    return found


def _handler_catches_importerror(handler: ast.ExceptHandler) -> bool:
    if handler.type is None:
        return True
    if isinstance(handler.type, ast.Name):
        return handler.type.id in IMPORT_EXC_NAMES
    if isinstance(handler.type, ast.Tuple):
        return any(isinstance(elt, ast.Name) and elt.id in IMPORT_EXC_NAMES for elt in handler.type.elts)
    return False


def _extract_import_groups_from_stmts(stmts: Sequence[ast.stmt]) -> List[List[str]]:
    """Returns conjunctive list of disjunctive import candidate groups.

    An unguarded `from vitrin import x` produces `[['vitrin.x']]` (must exist).
    A `try: from proofgate import a except ImportError: from vitrin import b` block
    produces `[['proofgate.a', 'vitrin.b']]` (at least one alternative must exist).
    """
    groups: List[List[str]] = []
    for stmt in stmts:
        direct = _stmt_direct_internal_imports(stmt)
        for imp in direct:
            groups.append([imp])
        if isinstance(stmt, ast.Try):
            catches_imp = any(_handler_catches_importerror(h) for h in stmt.handlers)
            if catches_imp:
                try_alts: List[str] = []
                for sub in stmt.body:
                    try_alts.extend(_stmt_direct_internal_imports(sub))
                handler_alts: List[str] = []
                has_non_internal_fallback = False
                for h in stmt.handlers:
                    if _handler_catches_importerror(h):
                        sub_groups = _extract_import_groups_from_stmts(h.body)
                        if sub_groups:
                            for sg in sub_groups:
                                handler_alts.extend(sg)
                        else:
                            has_non_internal_fallback = True
                if try_alts and not has_non_internal_fallback:
                    combined = sorted(set(try_alts + handler_alts))
                    if combined:
                        groups.append(combined)
            else:
                groups.extend(_extract_import_groups_from_stmts(stmt.body))
                for h in stmt.handlers:
                    groups.extend(_extract_import_groups_from_stmts(h.body))
            groups.extend(_extract_import_groups_from_stmts(stmt.orelse))
            groups.extend(_extract_import_groups_from_stmts(stmt.finalbody))
        elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.With, ast.AsyncWith, ast.For, ast.AsyncFor, ast.While)):
            groups.extend(_extract_import_groups_from_stmts(stmt.body))
    return groups


def audit_test_module_ast(test_source: str, module_name: str = "test_sample.py") -> Dict[str, Any]:
    tree = ast.parse(test_source)
    top_level_test_defs: List[str] = []
    testcase_classes: List[str] = []
    unconditional_pytest_import = False

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
            top_level_test_defs.append(node.name)
        elif isinstance(node, ast.ClassDef):
            for base in node.bases:
                base_name = ""
                if isinstance(base, ast.Name):
                    base_name = base.id
                elif isinstance(base, ast.Attribute):
                    base_name = base.attr
                if base_name.endswith("TestCase") or base_name.startswith("Test"):
                    testcase_classes.append(node.name)
                    break
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pytest" or alias.name.startswith("pytest."):
                    unconditional_pytest_import = True
        elif isinstance(node, ast.ImportFrom):
            if node.module and (node.module == "pytest" or node.module.startswith("pytest.")):
                unconditional_pytest_import = True

    import_groups = _extract_import_groups_from_stmts(tree.body)
    flat_imports = sorted({imp for grp in import_groups for imp in grp})
    unittest_discover_safe = (not unconditional_pytest_import) and (
        (len(top_level_test_defs) == 0) or (len(testcase_classes) > 0)
    )
    return {
        "module": module_name,
        "top_level_test_defs": sorted(top_level_test_defs),
        "testcase_classes": sorted(testcase_classes),
        "unconditional_pytest_import": unconditional_pytest_import,
        "internal_imports": flat_imports,
        "import_groups": import_groups,
        "unittest_discover_safe": unittest_discover_safe,
    }


def _module_dotted_exists(dotted: str, repo_files: Set[str]) -> bool:
    parts = dotted.split(".")
    rel_py = "/".join(parts) + ".py"
    rel_init = "/".join(parts) + "/__init__.py"
    if rel_py in repo_files or rel_init in repo_files:
        return True
    return False


def audit_surface_monotonicity(
    base_cli_src: str,
    head_cli_src: str,
    base_action_src: str,
    head_action_src: str,
    base_action_yml: str = "",
    head_action_yml: str = "",
    test_modules: Optional[Dict[str, str]] = None,
    repo_files: Optional[Iterable[str]] = None,
    deprecated_subcommands: Optional[Iterable[str]] = None,
    deprecated_options: Optional[Dict[str, Iterable[str]]] = None,
    deprecated_action_symbols: Optional[Iterable[str]] = None,
    extra_python_sources: Optional[Dict[str, str]] = None,
    min_vendi_vs2_bps: int = 12000,
) -> Dict[str, Any]:
    dep_sub = set(deprecated_subcommands or ())
    dep_opt = {k: set(v) for k, v in (deprecated_options or {}).items()}
    dep_act = set(deprecated_action_symbols or ())
    files_set = set(repo_files) if repo_files is not None else None
    violations: List[Dict[str, Any]] = []

    for label, text in (
        ("head_cli", head_cli_src),
        ("head_action", head_action_src),
        ("head_action_yml", head_action_yml),
        *((k, v) for k, v in (test_modules or {}).items()),
        *((k, v) for k, v in (extra_python_sources or {}).items()),
    ):
        if chr(36) in text:
            violations.append({"code": "PG-FFSM-KURAL3-CHR36", "target": label})

    base_cli = extract_cli_surface(base_cli_src)
    head_cli = extract_cli_surface(head_cli_src)
    base_act = extract_action_surface(base_action_src, base_action_yml)
    head_act = extract_action_surface(head_action_src, head_action_yml)

    dropped_sub = sorted(set(base_cli["subcommands"]) - set(head_cli["subcommands"]) - dep_sub)
    if dropped_sub:
        violations.append({"code": "PG-FFSM-R1-SUBCMD-DROP", "dropped": dropped_sub})

    for cmd, base_opts in base_cli["options_by_subcommand"].items():
        if cmd in dep_sub:
            continue
        head_opts = set(head_cli["options_by_subcommand"].get(cmd, ()))
        allowed_dep = dep_opt.get(cmd, set())
        dropped_opts = sorted(set(base_opts) - head_opts - allowed_dep)
        if dropped_opts:
            violations.append({"code": "PG-FFSM-R1-OPTION-DROP", "subcommand": cmd, "dropped": dropped_opts})

    dropped_act_syms = sorted(set(base_act["exported_symbols"]) - set(head_act["exported_symbols"]) - dep_act)
    if dropped_act_syms:
        violations.append({"code": "PG-FFSM-R2-ACTION-SYMBOL-DROP", "dropped": dropped_act_syms})

    dropped_modes = sorted(set(base_act["allowed_modes"]) - set(head_act["allowed_modes"]) - dep_sub)
    if dropped_modes:
        violations.append({"code": "PG-FFSM-R2-ACTION-MODE-DROP", "dropped": dropped_modes})

    dropped_inputs = sorted(set(base_act["action_inputs"]) - set(head_act["action_inputs"]))
    if dropped_inputs:
        violations.append({"code": "PG-FFSM-R2-ACTION-INPUT-DROP", "dropped": dropped_inputs})

    for mod_name, mod_src in sorted((test_modules or {}).items()):
        t_rep = audit_test_module_ast(mod_src, module_name=mod_name)
        if t_rep["unconditional_pytest_import"]:
            violations.append({"code": "PG-FFSM-R3-UNCOND-PYTEST", "module": mod_name})
        if t_rep["top_level_test_defs"] and not t_rep["testcase_classes"]:
            violations.append({
                "code": "PG-FFSM-R3-UNITTEST-BLIND",
                "module": mod_name,
                "top_level_count": len(t_rep["top_level_test_defs"]),
            })
        if files_set is not None:
            for grp in t_rep["import_groups"]:
                vitrin_only = [d for d in grp if d.startswith("vitrin.")]
                if not vitrin_only:
                    continue
                if not any(_module_dotted_exists(d, files_set) for d in grp):
                    violations.append({
                        "code": "PG-FFSM-R3-MISSING-REPO-MODULE",
                        "module": mod_name,
                        "missing_import": vitrin_only[0],
                    })

    if head_cli["handler_count"] >= 2 and head_cli["vendi_vs2_bps"] < min_vendi_vs2_bps:
        violations.append({
            "code": "PG-FFSM-R4-CLONE-COLLAPSE",
            "vendi_vs2_bps": head_cli["vendi_vs2_bps"],
            "floor_bps": min_vendi_vs2_bps,
        })

    for src_name, src_code in (
        ("proofgate/cli.py", head_cli_src),
        ("proofgate/action_runner.py", head_action_src),
        *((k, v) for k, v in (extra_python_sources or {}).items()),
    ):
        violations.extend(scan_control_byte_regex_corruption(src_code, filename=src_name))

    verdict = "ACCEPT" if not violations else "REJECT"
    summary_core = {
        "gate_id": GATE_ID,
        "verdict": verdict,
        "violation_count": len(violations),
        "violations": violations,
        "base_subcommand_count": len(base_cli["subcommands"]),
        "head_subcommand_count": len(head_cli["subcommands"]),
        "base_action_symbol_count": len(base_act["exported_symbols"]),
        "head_action_symbol_count": len(head_act["exported_symbols"]),
        "head_vendi_vs2_bps": head_cli["vendi_vs2_bps"],
    }
    summary_core["receipt_sha256"] = _canonical_sha256(summary_core)
    return summary_core


def _git_show(repo_root: pathlib.Path, ref: str, rel_path: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "show", f"{ref}:{rel_path}"],
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout if proc.returncode == 0 else ""


def _git_ls_files(repo_root: pathlib.Path, ref: str) -> List[str]:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "ls-tree", "-r", "--name-only", ref],
        capture_output=True,
        text=True,
        check=True,
    )
    return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]


def compare_git_revisions(repo_root: pathlib.Path, base_ref: str, head_ref: str) -> Dict[str, Any]:
    head_files = _git_ls_files(repo_root, head_ref)
    test_mods: Dict[str, str] = {}
    for rel in head_files:
        if rel.startswith("tests/test_") and rel.endswith(".py"):
            test_mods[rel] = _git_show(repo_root, head_ref, rel)
    return audit_surface_monotonicity(
        base_cli_src=_git_show(repo_root, base_ref, "proofgate/cli.py"),
        head_cli_src=_git_show(repo_root, head_ref, "proofgate/cli.py"),
        base_action_src=_git_show(repo_root, base_ref, "proofgate/action_runner.py"),
        head_action_src=_git_show(repo_root, head_ref, "proofgate/action_runner.py"),
        base_action_yml=_git_show(repo_root, base_ref, "action.yml"),
        head_action_yml=_git_show(repo_root, head_ref, "action.yml"),
        test_modules=test_mods,
        repo_files=head_files,
    )


def run_self_test() -> Dict[str, Any]:
    base_cli = (
        "import argparse\n"
        "def _cmd_ast(ns):\n    return int(bool(ns))\n"
        "def _cmd_pg34(ns):\n    out = [x for x in range(3) if x != 1]\n    return len(out)\n"
        "def build():\n"
        "    ap = argparse.ArgumentParser()\n"
        "    sub = ap.add_subparsers()\n"
        "    p1 = sub.add_parser('check-ast-v3', aliases=['ast-v3'])\n"
        "    p1.add_argument('--sarif-out')\n"
        "    p2 = sub.add_parser('check-pg34-v3')\n"
        "    p2.add_argument('--audit-workflows')\n"
        "    return ap\n"
    )
    base_act = (
        "ALLOWED_ACTION_MODES = frozenset({'check-ast-v3', 'check-pg34-v3'})\n"
        "def _parse_strict_bool(v: str) -> bool:\n    return v == 'true'\n"
        "def run_from_env() -> int:\n    return 0\n"
    )
    yml = "inputs:\n  mode:\n    required: false\n  ast-v3:\n    required: false\n"
    good_test = (
        "import unittest\n"
        "try:\n    from proofgate import live_router\nexcept ImportError:\n    from vitrin import missing_fallback\n"
        "def test_top():\n    assert live_router is not None\n"
        "class TestDemo(unittest.TestCase):\n"
        "    def test_ok(self):\n        self.assertTrue(True)\n"
    )
    ok_res = audit_surface_monotonicity(
        base_cli,
        base_cli,
        base_act,
        base_act,
        yml,
        yml,
        test_modules={"tests/test_demo.py": good_test},
        repo_files={"proofgate/live_router.py", "tests/test_demo.py"},
    )
    assert ok_res["verdict"] == "ACCEPT", ok_res

    broken_cli = base_cli.replace("    p2.add_argument('--audit-workflows')\n", "")
    broken_act = "def run_from_env() -> int:\n    return 0\n"
    bad_regex = "import re\nSORRY_RE = re.compile('" + chr(8) + "sorry" + chr(8) + "')\n"
    bad_test = "import pytest\nfrom vitrin import missing_mod\ndef test_only():\n    assert True\n"
    bad_res = audit_surface_monotonicity(
        base_cli,
        broken_cli,
        base_act,
        broken_act,
        yml,
        yml,
        test_modules={"tests/test_bad.py": bad_test},
        repo_files={"tests/test_bad.py"},
        extra_python_sources={"tools/oto_yayin_mock.py": bad_regex},
    )
    codes = {v["code"] for v in bad_res["violations"]}
    expected = {
        "PG-FFSM-R1-OPTION-DROP",
        "PG-FFSM-R2-ACTION-SYMBOL-DROP",
        "PG-FFSM-R2-ACTION-MODE-DROP",
        "PG-FFSM-R3-UNCOND-PYTEST",
        "PG-FFSM-R3-UNITTEST-BLIND",
        "PG-FFSM-R3-MISSING-REPO-MODULE",
        "PG-FFSM-R5-CTRL-BYTE-REGEX",
    }
    assert bad_res["verdict"] == "REJECT" and expected.issubset(codes), bad_res
    return {"status": "PASS", "accept_vs2_bps": ok_res["head_vendi_vs2_bps"], "caught_codes": sorted(codes)}


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="ProofGate AST Fast-Forward Surface Monotonicity Gate")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--repo-root", type=pathlib.Path, default=None)
    ap.add_argument("--compare-git", nargs=2, metavar=("BASE_REF", "HEAD_REF"), default=None)
    ns = ap.parse_args(argv)
    if ns.self_test:
        rep = run_self_test()
        print(json.dumps(rep, sort_keys=True))
        return 0
    if ns.repo_root and ns.compare_git:
        rep = compare_git_revisions(ns.repo_root, ns.compare_git[0], ns.compare_git[1])
        print(json.dumps(rep, indent=2, sort_keys=True))
        return 0 if rep["verdict"] == "ACCEPT" else 1
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
