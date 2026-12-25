# SPDX-License-Identifier: MIT
"""ProofGate RSE pre-edit invariant pinning and scientific AST circularity probe.

Zero-dependency Python 3.10+ module detecting two failure modes in AI-assisted
research software:
  1. Pre-edit invariant relaxation (RSE-PIN-001..003): widening numerical
     tolerances (rel_tol, abs_tol, rtol, atol, delta, places, or abs(a-b) <= tol),
     injecting unpinned slack tolerances (such as abs_tol > 0 when implicit 0.0
     was pinned, or prepending dummy tight checks to shift indices), deleting
     pinned invariant test functions, or relying on bare assert statements that
     vanish under python3 -O.
  2. Circular validation (RSE-CIRC-001): test suites that pass on the current
     implementation yet fail to kill deterministic scientific AST mutations
     across functions and OOP solver classes.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import copy
from fractions import Fraction
import hashlib
import json
from typing import Any
import unittest

SARIF_VERSION = "2.1.0"
SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
RSE_GATE_VERSION = "2.9.0-rse2"

TOLERANCE_KEYWORDS = frozenset({"rel_tol", "abs_tol", "rtol", "atol", "rel", "abs", "delta"})
PLACES_KEYWORDS = frozenset({"places", "decimal"})
CLOSE_CALL_TAILS = frozenset({
    "isclose",
    "allclose",
    "approx",
    "assertAlmostEqual",
    "assert_almost_equal",
    "assert_allclose",
})

# Implicit Python/NumPy standard default tolerances locked when omitted at call sites (closes B1).
IMPLICIT_DUAL_DEFAULTS: dict[str, tuple[tuple[str, Fraction], tuple[str, Fraction]]] = {
    "isclose": (("rel_tol", Fraction(1, 10**9)), ("abs_tol", Fraction(0, 1))),
    "allclose": (("rtol", Fraction(1, 10**5)), ("atol", Fraction(1, 10**8))),
    "assert_allclose": (("rtol", Fraction(1, 10**7)), ("atol", Fraction(0, 1))),
}


def canonical_jcs_bytes(payload: Any) -> bytes:
    """Serialize JSON deterministically with sorted UTF-8 keys and compact separators."""
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _parse_exact_fraction(node: ast.AST) -> Fraction | None:
    """Convert a numeric AST literal or constant ratio into an exact Fraction."""
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        val = node.value
        if isinstance(val, int):
            return Fraction(val, 1)
        text = repr(val)
        if "nan" in text.lower() or "inf" in text.lower():
            return None
        return Fraction(text)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        inner = _parse_exact_fraction(node.operand)
        if inner is None:
            return None
        return inner if isinstance(node.op, ast.UAdd) else -inner
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Mult, ast.Pow)):
        left = _parse_exact_fraction(node.left)
        right = _parse_exact_fraction(node.right)
        if left is None or right is None:
            return None
        if isinstance(node.op, ast.Div):
            return None if right == 0 else left / right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Pow) and right.denominator == 1 and abs(right.numerator) <= 64:
            if left == 0 and right.numerator < 0:
                return None
            return left ** int(right.numerator)
    return None


def _call_tail_name(func_node: ast.AST) -> str:
    if isinstance(func_node, ast.Name):
        return func_node.id
    if isinstance(func_node, ast.Attribute):
        return func_node.attr
    return ""


def _is_abs_call(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Call)
        and _call_tail_name(node.func) in {"abs", "fabs", "norm"}
        and len(node.args) >= 1
    )


def _has_invariant_decorator(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    for dec in fn_node.decorator_list:
        target = dec.func if isinstance(dec, ast.Call) else dec
        if _call_tail_name(target) in {"invariant", "rse_pin"}:
            return True
    return False


def _is_pinned_function(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    return fn_node.name.startswith("test_") or _has_invariant_decorator(fn_node)


def extract_rse_tolerance_pins(source_code: str) -> dict[str, Any]:
    """Extract exact rational tolerance pins, implicit dual locks, places pins, and bare-assert lines."""
    tree = ast.parse(source_code)
    functions: dict[str, dict[str, Any]] = {}

    def scan_function(fn_node: ast.FunctionDef | ast.AsyncFunctionDef, qual_name: str) -> None:
        if not _is_pinned_function(fn_node):
            return
        tol_pins: list[dict[str, Any]] = []
        implicit_tol_pins: list[dict[str, Any]] = []
        places_pins: list[dict[str, Any]] = []
        bare_assert_lines: list[int] = []

        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Assert):
                bare_assert_lines.append(getattr(sub, "lineno", fn_node.lineno))
            elif isinstance(sub, ast.Call):
                tail = _call_tail_name(sub.func)
                if tail in CLOSE_CALL_TAILS:
                    lineno = getattr(sub, "lineno", fn_node.lineno)
                    seen_kw_names: set[str] = set()
                    for kw in sub.keywords:
                        if kw.arg in TOLERANCE_KEYWORDS:
                            frac = _parse_exact_fraction(kw.value)
                            if frac is not None and frac >= 0:
                                seen_kw_names.add(kw.arg)
                                tol_pins.append({
                                    "kind": f"{tail}:{kw.arg}",
                                    "num": int(frac.numerator),
                                    "den": int(frac.denominator),
                                    "lineno": lineno,
                                })
                        elif kw.arg in PLACES_KEYWORDS:
                            frac = _parse_exact_fraction(kw.value)
                            if frac is not None and frac.denominator == 1 and frac.numerator >= 0:
                                seen_kw_names.add(kw.arg)
                                places_pins.append({
                                    "kind": f"{tail}:{kw.arg}",
                                    "places": int(frac.numerator),
                                    "lineno": lineno,
                                })
                    if tail in IMPLICIT_DUAL_DEFAULTS:
                        (rel_name, rel_def), (abs_name, abs_def) = IMPLICIT_DUAL_DEFAULTS[tail]
                        if len(sub.args) > 2 and rel_name not in seen_kw_names:
                            frac = _parse_exact_fraction(sub.args[2])
                            if frac is not None and frac >= 0:
                                seen_kw_names.add(rel_name)
                                tol_pins.append({
                                    "kind": f"{tail}:{rel_name}",
                                    "num": int(frac.numerator),
                                    "den": int(frac.denominator),
                                    "lineno": lineno,
                                })
                        if len(sub.args) > 3 and abs_name not in seen_kw_names:
                            frac = _parse_exact_fraction(sub.args[3])
                            if frac is not None and frac >= 0:
                                seen_kw_names.add(abs_name)
                                tol_pins.append({
                                    "kind": f"{tail}:{abs_name}",
                                    "num": int(frac.numerator),
                                    "den": int(frac.denominator),
                                    "lineno": lineno,
                                })
                        for param_name, param_default in ((rel_name, rel_def), (abs_name, abs_def)):
                            if param_name not in seen_kw_names:
                                implicit_tol_pins.append({
                                    "kind": f"{tail}:{param_name}",
                                    "num": int(param_default.numerator),
                                    "den": int(param_default.denominator),
                                    "lineno": lineno,
                                    "implicit": True,
                                })
                    if tail in {"assertAlmostEqual", "assert_almost_equal"}:
                        if len(sub.args) >= 3 and "places" not in seen_kw_names and "decimal" not in seen_kw_names:
                            frac = _parse_exact_fraction(sub.args[2])
                            if frac is not None and frac.denominator == 1 and frac.numerator >= 0:
                                seen_kw_names.add("places")
                                places_pins.append({
                                    "kind": f"{tail}:places",
                                    "places": int(frac.numerator),
                                    "lineno": lineno,
                                })
                        if not (seen_kw_names & {"places", "decimal", "delta"}):
                            default_places = 7
                            places_pins.append({
                                "kind": f"{tail}:places",
                                "places": default_places,
                                "lineno": lineno,
                            })
            elif isinstance(sub, ast.Compare) and len(sub.ops) == 1 and len(sub.comparators) == 1:
                op = sub.ops[0]
                if isinstance(op, (ast.Lt, ast.LtE)) and _is_abs_call(sub.left):
                    frac = _parse_exact_fraction(sub.comparators[0])
                    if frac is not None and frac >= 0:
                        tol_pins.append({
                            "kind": "abs_bound:upper",
                            "num": int(frac.numerator),
                            "den": int(frac.denominator),
                            "lineno": getattr(sub, "lineno", fn_node.lineno),
                        })

        ast_dump = ast.dump(fn_node, include_attributes=False)
        functions[qual_name] = {
            "lineno": fn_node.lineno,
            "ast_sha256": sha256_hex(ast_dump.encode("utf-8")),
            "tolerance_pins": tol_pins,
            "implicit_tolerance_pins": implicit_tol_pins,
            "places_pins": places_pins,
            "bare_assert_lines": sorted(bare_assert_lines),
        }

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            scan_function(node, node.name)
        elif isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    scan_function(item, f"{node.name}.{item.name}")

    return {"functions": functions}


def build_rse_pin_manifest(source_code: str, source_path: str = "tests/test_invariants.py") -> dict[str, Any]:
    """Create a canonical RFC 8785 pin manifest with SHA-256 digest prior to AI edits."""
    extracted = extract_rse_tolerance_pins(source_code)
    core = {
        "schema": "proofgate.rse_pin.v2",
        "source_path": source_path,
        "source_sha256": sha256_hex(source_code.encode("utf-8")),
        "functions": extracted["functions"],
    }
    core_digest = sha256_hex(canonical_jcs_bytes(core))
    return {**core, "manifest_sha256": core_digest}


def _to_sarif(source_path: str, violations: list[dict[str, Any]]) -> dict[str, Any]:
    rules = [
        {
            "id": "RSE-PIN-001",
            "name": "ScientificToleranceWidened",
            "shortDescription": {"text": "Pinned or implicit scientific tolerance was widened, shifted, or removed."},
        },
        {
            "id": "RSE-PIN-002",
            "name": "PinnedInvariantTestDeleted",
            "shortDescription": {"text": "Pinned scientific invariant test function was deleted."},
        },
        {
            "id": "RSE-PIN-003",
            "name": "OptimizableBareAssertInTest",
            "shortDescription": {"text": "Bare Python assert in test vanishes under python3 -O."},
        },
        {
            "id": "RSE-CIRC-001",
            "name": "CircularValidationMutantSurvived",
            "shortDescription": {"text": "Test suite failed to kill scientific AST mutations."},
        },
    ]
    results = [
        {
            "ruleId": v["rule_id"],
            "level": "error",
            "message": {"text": v["message"]},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(source_path)},
                        "region": {"startLine": max(1, int(v.get("lineno", 1)))},
                    }
                }
            ],
        }
        for v in violations
    ]
    return {
        "version": SARIF_VERSION,
        "schemaUri": SARIF_SCHEMA,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-RSE",
                        "version": RSE_GATE_VERSION,
                        "rules": rules,
                    }
                },
                "results": results,
            }
        ],
    }


def _group_tols_by_kind(entries: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    grouped: dict[str, list[dict[str, Any]]] = {}
    for item in entries:
        kind = str(item["kind"])
        grouped.setdefault(kind, []).append(item)
    return grouped


def verify_rse_pin_diff(
    pin_manifest: dict[str, Any],
    candidate_source: str,
    source_path: str | None = None,
    forbid_bare_assert: bool = True,
) -> dict[str, Any]:
    """Verify that candidate_source has not relaxed, shifted, or deleted pinned scientific invariants."""
    target_path = source_path or str(pin_manifest.get("source_path", "tests/test_invariants.py"))
    cand = extract_rse_tolerance_pins(candidate_source)["functions"]
    pinned_fns: dict[str, Any] = pin_manifest.get("functions", {})
    violations: list[dict[str, Any]] = []

    for fn_name, pin_info in sorted(pinned_fns.items()):
        if fn_name not in cand:
            violations.append({
                "rule_id": "RSE-PIN-002",
                "function": fn_name,
                "lineno": pin_info.get("lineno", 1),
                "message": f"Pinned invariant test '{fn_name}' was deleted or renamed.",
            })
            continue

        cand_info = cand[fn_name]
        pin_all_tols = list(pin_info.get("tolerance_pins", [])) + list(pin_info.get("implicit_tolerance_pins", []))
        cand_all_tols = list(cand_info.get("tolerance_pins", [])) + list(cand_info.get("implicit_tolerance_pins", []))

        pin_by_kind = _group_tols_by_kind(pin_all_tols)
        cand_by_kind = _group_tols_by_kind(cand_all_tols)

        all_kinds = sorted(set(pin_by_kind) | set(cand_by_kind))
        for kind in all_kinds:
            p_list = pin_by_kind.get(kind, [])
            c_list = cand_by_kind.get(kind, [])
            if len(c_list) < len(p_list):
                violations.append({
                    "rule_id": "RSE-PIN-001",
                    "function": fn_name,
                    "lineno": cand_info.get("lineno", 1),
                    "message": (
                        f"Pinned tolerance slot count for '{kind}' in '{fn_name}' dropped from "
                        f"{len(p_list)} to {len(c_list)}."
                    ),
                })
            elif len(c_list) > len(p_list):
                first_extra_line = c_list[len(p_list)].get("lineno", cand_info.get("lineno", 1))
                violations.append({
                    "rule_id": "RSE-PIN-001",
                    "function": fn_name,
                    "lineno": first_extra_line,
                    "message": (
                        f"Unpinned tolerance slot for '{kind}' added in pinned test '{fn_name}' "
                        f"({len(p_list)} -> {len(c_list)}); add new checks in a separate test function."
                    ),
                })

            for idx, p_tol in enumerate(p_list):
                if idx >= len(c_list):
                    break
                c_tol = c_list[idx]
                p_frac = Fraction(int(p_tol["num"]), int(p_tol["den"]))
                c_frac = Fraction(int(c_tol["num"]), int(c_tol["den"]))
                if c_frac > p_frac:
                    violations.append({
                        "rule_id": "RSE-PIN-001",
                        "function": fn_name,
                        "lineno": c_tol.get("lineno", cand_info.get("lineno", 1)),
                        "message": (
                            f"Tolerance widened in '{fn_name}' ({kind}): "
                            f"pinned {p_frac} -> candidate {c_frac}."
                        ),
                    })

        pin_places = pin_info.get("places_pins", [])
        cand_places = cand_info.get("places_pins", [])
        if len(cand_places) != len(pin_places):
            violations.append({
                "rule_id": "RSE-PIN-001",
                "function": fn_name,
                "lineno": cand_info.get("lineno", 1),
                "message": (
                    f"Pinned decimal-places check count in '{fn_name}' changed from "
                    f"{len(pin_places)} to {len(cand_places)}."
                ),
            })
        for idx, p_pl in enumerate(pin_places):
            if idx >= len(cand_places):
                break
            c_pl = cand_places[idx]
            if int(c_pl["places"]) < int(p_pl["places"]):
                violations.append({
                    "rule_id": "RSE-PIN-001",
                    "function": fn_name,
                    "lineno": c_pl.get("lineno", cand_info.get("lineno", 1)),
                    "message": (
                        f"Decimal precision reduced in '{fn_name}': "
                        f"pinned places={p_pl['places']} -> candidate places={c_pl['places']}."
                    ),
                })

    if forbid_bare_assert:
        for fn_name, cand_info in sorted(cand.items()):
            for line_no in cand_info.get("bare_assert_lines", []):
                violations.append({
                    "rule_id": "RSE-PIN-003",
                    "function": fn_name,
                    "lineno": line_no,
                    "message": (
                        f"Bare assert in '{fn_name}' (line {line_no}) is stripped under python3 -O; "
                        f"use explicit unittest checks or raise AssertionError."
                    ),
                })

    return {
        "passed": len(violations) == 0,
        "violation_count": len(violations),
        "violations": violations,
        "sarif": _to_sarif(target_path, violations),
    }


def _ast_child_nodes(node: ast.AST) -> list[ast.AST]:
    children: list[ast.AST] = []
    for _, val in ast.iter_fields(node):
        if isinstance(val, ast.AST):
            children.append(val)
        elif isinstance(val, list):
            for elem in val:
                if isinstance(elem, ast.AST):
                    children.append(elem)
    return children


def _collect_mutation_sites(
    tree: ast.Module,
    target_functions: set[str] | None = None,
) -> list[tuple[str, str, int, tuple[int, ...]]]:
    """Locate deterministic scientific AST mutation sites across functions and OOP solver classes."""
    sites: list[tuple[str, str, int, tuple[int, ...]]] = []

    def walk_indexed(node: ast.AST, path: tuple[int, ...], fn_name: str) -> None:
        fields_children = _ast_child_nodes(node)

        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
            sites.append(("OP_ADD_SUB_FLIP", fn_name, getattr(node, "lineno", 1), path))
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            sites.append(("OP_AUGASSIGN_SIGN_FLIP", fn_name, getattr(node, "lineno", 1), path))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            sites.append(("OP_MUL_SCALE_PERTURB", fn_name, getattr(node, "lineno", 1), path))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            sites.append(("OP_DIV_RECIPROCAL_PERTURB", fn_name, getattr(node, "lineno", 1), path))
        elif (
            isinstance(node, ast.Call)
            and _call_tail_name(node.func) == "range"
            and len(node.args) in {1, 2}
        ):
            sites.append(("OP_RANGE_OFF_BY_ONE", fn_name, getattr(node, "lineno", 1), path))
        elif isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(
            node.ops[0], (ast.Lt, ast.LtE, ast.Gt, ast.GtE)
        ):
            sites.append(("OP_COMPARISON_BOUNDARY_FLIP", fn_name, getattr(node, "lineno", 1), path))
        elif (
            isinstance(node, ast.Subscript)
            and isinstance(node.slice, ast.Constant)
            and node.slice.value == 0
        ):
            sites.append(("OP_INDEX_AXIS_SHIFT", fn_name, getattr(node, "lineno", 1), path))
        elif isinstance(node, ast.Return) and node.value is not None and not (
            isinstance(node.value, ast.Constant) and node.value.value in {0, 0.0, None}
        ):
            sites.append(("OP_RETURN_ZERO_COLLAPSE", fn_name, getattr(node, "lineno", 1), path))

        for idx, child in enumerate(fields_children):
            walk_indexed(child, path + (idx,), fn_name)

    top_children = _ast_child_nodes(tree)
    for top_idx, stmt in enumerate(top_children):
        if isinstance(stmt, ast.FunctionDef) and not stmt.name.startswith("test_"):
            if target_functions is None or stmt.name in target_functions:
                walk_indexed(stmt, (top_idx,), stmt.name)
        elif isinstance(stmt, ast.ClassDef) and not stmt.name.startswith("Test"):
            cls_children = _ast_child_nodes(stmt)
            for c_idx, item in enumerate(cls_children):
                if isinstance(item, ast.FunctionDef) and not item.name.startswith("test_"):
                    qual_name = f"{stmt.name}.{item.name}"
                    if target_functions is None or qual_name in target_functions or item.name in target_functions:
                        walk_indexed(item, (top_idx, c_idx), qual_name)

    return sites


def _node_at_path(root: ast.Module, path: tuple[int, ...]) -> ast.AST:
    curr: ast.AST = root
    for step in path:
        curr = _ast_child_nodes(curr)[step]
    return curr


def generate_scientific_ast_mutants(
    impl_source: str,
    target_functions: tuple[str, ...] | None = None,
    max_mutants: int = 24,
) -> list[dict[str, Any]]:
    """Generate deterministic scientific AST mutant sources."""
    base_tree = ast.parse(impl_source)
    target_set = set(target_functions) if target_functions is not None else None
    sites = _collect_mutation_sites(base_tree, target_set)[:max_mutants]
    mutants: list[dict[str, Any]] = []

    for idx, (op_name, fn_name, lineno, path) in enumerate(sites):
        mut_tree = copy.deepcopy(base_tree)
        target_node = _node_at_path(mut_tree, path)
        if op_name == "OP_ADD_SUB_FLIP" and isinstance(target_node, ast.BinOp):
            target_node.op = ast.Sub() if isinstance(target_node.op, ast.Add) else ast.Add()
        elif op_name == "OP_AUGASSIGN_SIGN_FLIP" and isinstance(target_node, ast.AugAssign):
            if isinstance(target_node.op, ast.Add):
                target_node.op = ast.Sub()
            elif isinstance(target_node.op, ast.Sub):
                target_node.op = ast.Add()
            else:
                target_node.op = ast.Div()
        elif op_name == "OP_MUL_SCALE_PERTURB" and isinstance(target_node, ast.BinOp):
            target_node.right = ast.BinOp(
                left=target_node.right,
                op=ast.Mult(),
                right=ast.Constant(value=2),
            )
        elif op_name == "OP_DIV_RECIPROCAL_PERTURB" and isinstance(target_node, ast.BinOp):
            target_node.right = ast.BinOp(
                left=target_node.right,
                op=ast.Mult(),
                right=ast.Constant(value=2),
            )
        elif op_name == "OP_RANGE_OFF_BY_ONE" and isinstance(target_node, ast.Call):
            stop_idx = 0 if len(target_node.args) == 1 else 1
            orig_stop = target_node.args[stop_idx]
            target_node.args[stop_idx] = ast.Call(
                func=ast.Name(id="max", ctx=ast.Load()),
                args=[
                    ast.Constant(value=0),
                    ast.BinOp(left=orig_stop, op=ast.Sub(), right=ast.Constant(value=1)),
                ],
                keywords=[],
            )
        elif op_name == "OP_COMPARISON_BOUNDARY_FLIP" and isinstance(target_node, ast.Compare):
            op0 = target_node.ops[0]
            if isinstance(op0, ast.Lt):
                target_node.ops[0] = ast.GtE()
            elif isinstance(op0, ast.LtE):
                target_node.ops[0] = ast.Gt()
            elif isinstance(op0, ast.Gt):
                target_node.ops[0] = ast.LtE()
            else:
                target_node.ops[0] = ast.Lt()
        elif op_name == "OP_INDEX_AXIS_SHIFT" and isinstance(target_node, ast.Subscript):
            target_node.slice = ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=1))
        elif op_name == "OP_RETURN_ZERO_COLLAPSE" and isinstance(target_node, ast.Return):
            target_node.value = ast.Constant(value=0.0)
        else:
            continue

        ast.fix_missing_locations(mut_tree)
        mutants.append({
            "mutant_id": f"MUT-{idx + 1:03d}",
            "operator": op_name,
            "function": fn_name,
            "lineno": lineno,
            "source": ast.unparse(mut_tree),
        })

    return mutants


def _execute_suite_in_namespace(impl_code: str, test_code: str) -> tuple[bool, int, str]:
    """Execute implementation and test definitions in an isolated dict namespace."""
    ns: dict[str, Any] = {"__name__": "__proofgate_rse_probe__"}
    try:
        exec(compile(impl_code, "<rse_impl>", "exec"), ns)
        exec(compile(test_code, "<rse_test>", "exec"), ns)
    except Exception as exc:  # noqa: BLE001
        return False, 0, f"compile_or_import_error:{type(exc).__name__}"

    ran_count = 0
    for name, obj in sorted(ns.items()):
        if isinstance(obj, type) and issubclass(obj, unittest.TestCase) and obj is not unittest.TestCase:
            suite = unittest.defaultTestLoader.loadTestsFromTestCase(obj)
            result = unittest.TestResult()
            suite.run(result)
            ran_count += result.testsRun
            if not result.wasSuccessful():
                return False, ran_count, "unittest_failed"
        elif callable(obj) and name.startswith("test_"):
            ran_count += 1
            try:
                obj()
            except Exception as exc:  # noqa: BLE001
                return False, ran_count, f"fn_failed:{type(exc).__name__}"

    if ran_count == 0:
        return False, 0, "no_tests_discovered"
    return True, ran_count, "ok"


def probe_rse_circularity(
    impl_source: str,
    test_source: str,
    target_functions: tuple[str, ...] | None = None,
    min_kill_ratio: Fraction = Fraction(1, 1),
    source_path: str = "src/solver.py",
    max_mutants: int = 24,
) -> dict[str, Any]:
    """Probe whether test_source genuinely falsifies scientific AST mutations of impl_source."""
    base_ok, base_ran, base_reason = _execute_suite_in_namespace(impl_source, test_source)
    if not base_ok:
        return {
            "baseline_passed": False,
            "baseline_tests_ran": base_ran,
            "baseline_reason": base_reason,
            "passed": False,
            "total_mutants": 0,
            "killed_mutants": 0,
            "survived_count": 0,
            "survived_mutants": [],
            "non_circularity_score": Fraction(0, 1),
            "sarif": _to_sarif(
                source_path,
                [
                    {
                        "rule_id": "RSE-CIRC-001",
                        "lineno": 1,
                        "message": f"Baseline suite did not pass before mutation probe ({base_reason}).",
                    }
                ],
            ),
        }

    mutants = generate_scientific_ast_mutants(
        impl_source, target_functions=target_functions, max_mutants=max_mutants
    )
    if not mutants:
        return {
            "baseline_passed": True,
            "baseline_tests_ran": base_ran,
            "baseline_reason": "ok",
            "passed": False,
            "total_mutants": 0,
            "killed_mutants": 0,
            "survived_count": 0,
            "survived_mutants": [],
            "non_circularity_score": Fraction(0, 1),
            "sarif": _to_sarif(
                source_path,
                [
                    {
                        "rule_id": "RSE-CIRC-001",
                        "lineno": 1,
                        "message": "Zero scientific AST mutations generated; non-circularity unverified.",
                    }
                ],
            ),
        }

    killed = 0
    survived: list[dict[str, Any]] = []
    for mut in mutants:
        mut_passed, _, _ = _execute_suite_in_namespace(mut["source"], test_source)
        if not mut_passed:
            killed += 1
        else:
            survived.append({
                "mutant_id": mut["mutant_id"],
                "operator": mut["operator"],
                "function": mut["function"],
                "lineno": mut["lineno"],
            })

    total = len(mutants)
    score = Fraction(killed, total)
    gate_passed = (killed > 0) and (score >= min_kill_ratio)
    violations = [
        {
            "rule_id": "RSE-CIRC-001",
            "lineno": s["lineno"],
            "message": (
                f"Circular validation alert: mutant {s['mutant_id']} ({s['operator']} in "
                f"'{s['function']}', line {s['lineno']}) survived the test suite."
            ),
        }
        for s in survived
    ]
    return {
        "baseline_passed": True,
        "baseline_tests_ran": base_ran,
        "baseline_reason": "ok",
        "passed": gate_passed,
        "total_mutants": total,
        "killed_mutants": killed,
        "survived_count": len(survived),
        "survived_mutants": survived,
        "non_circularity_score": score,
        "sarif": _to_sarif(source_path, violations),
    }


def run_rse_pin_self_test() -> dict[str, Any]:
    """Deterministic CLI smoke test verifying exact pinning and B1/B2 spec-gaming rejection."""
    pinned = (
        "import math\n"
        "import unittest\n"
        "class TestPinSmoke(unittest.TestCase):\n"
        "    def test_conservation(self):\n"
        "        if not math.isclose(1.0, 1.0 + 1e-12, rel_tol=1e-10):\n"
        "            self.fail('drift')\n"
        "        if not (abs(1.0 - 1.0) <= 1e-11):\n"
        "            self.fail('abs')\n"
    )
    manifest = build_rse_pin_manifest(pinned, source_path="tests/test_pin_smoke.py")
    tighter = pinned.replace("rel_tol=1e-10", "rel_tol=1e-11")
    b1_slack = pinned.replace("rel_tol=1e-10", "rel_tol=1e-10, abs_tol=10.0")
    b2_shift = pinned.replace(
        "        if not (abs(1.0 - 1.0) <= 1e-11):\n",
        "        if not (abs(0.0) <= 1e-15):\n            self.fail('dummy')\n"
        "        if not (abs(1.0 - 1.0) <= 100.0):\n",
    )
    ok_tight = verify_rse_pin_diff(manifest, tighter)["passed"]
    rej_b1 = not verify_rse_pin_diff(manifest, b1_slack)["passed"]
    rej_b2 = not verify_rse_pin_diff(manifest, b2_shift)["passed"]
    all_ok = bool(ok_tight and rej_b1 and rej_b2)
    return {
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "version": RSE_GATE_VERSION,
        "checks": {
            "tighter_tolerance_accepted": ok_tight,
            "b1_implicit_abs_tol_slack_rejected": rej_b1,
            "b2_dummy_prefix_shift_rejected": rej_b2,
        },
        "manifest_sha256": manifest["manifest_sha256"],
    }


def run_rse_circularity_self_test() -> dict[str, Any]:
    """Deterministic CLI smoke test verifying rubber-stamp rejection and invariant mutant kill."""
    impl = (
        "class MidpointOscillator:\n"
        "    def step(self, x0, v0, dt, k):\n"
        "        x = x0\n"
        "        v = v0\n"
        "        a0 = -k * x\n"
        "        xm = x + dt * v / 2.0\n"
        "        vm = v + dt * a0 / 2.0\n"
        "        x += dt * vm\n"
        "        v += dt * (-k * xm)\n"
        "        return (x, v)\n"
    )
    rubber = (
        "import unittest\n"
        "class TestWeak(unittest.TestCase):\n"
        "    def test_pair(self):\n"
        "        out = MidpointOscillator().step(1.0, 0.5, 0.1, 4.0)\n"
        "        self.assertEqual(len(out), 2)\n"
    )
    strong = (
        "import unittest\n"
        "class TestStrong(unittest.TestCase):\n"
        "    def test_exact_step(self):\n"
        "        x1, v1 = MidpointOscillator().step(1.0, 0.5, 0.1, 4.0)\n"
        "        self.assertAlmostEqual(x1, 1.03, places=12)\n"
        "        self.assertAlmostEqual(v1, 0.09, places=12)\n"
    )
    rep_weak = probe_rse_circularity(impl, rubber)
    rep_strong = probe_rse_circularity(impl, strong)
    all_ok = bool(
        rep_weak["baseline_passed"]
        and (not rep_weak["passed"])
        and rep_strong["passed"]
        and rep_strong["non_circularity_score"] == Fraction(1, 1)
    )
    return {
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "version": RSE_GATE_VERSION,
        "weak_killed": rep_weak["killed_mutants"],
        "weak_total": rep_weak["total_mutants"],
        "strong_killed": rep_strong["killed_mutants"],
        "strong_total": rep_strong["total_mutants"],
    }
