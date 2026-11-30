"""ProofGate v2.1 INV-10 Transitive Axiom Closure & SLSA/Merkle Receipt Gate.

Zero external dependencies, zero literal chr(36), fail-closed by design.
"""
from __future__ import annotations

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

MODULE_VERSION_INV10_V21 = "2.1.0"

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

FORBIDDEN_AXIOMS: frozenset[str] = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.ofReduceNat",
})

_THEOREM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_CUSTOM_AXIOM_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_SORRY_RE = re.compile(r"\b(?:sorry|admit|sorryAx)\b")
_TRUST_BYPASS_RE = re.compile(r"\b(?:native_decide|bv_decide|ofReduceBool|trustCompiler|skipKernelTC)\b")
_AUTO_IMPLICIT_FALSE_RE = re.compile(r"^\s*set_option\s+autoImplicit\s+false\b", re.MULTILINE)


@dataclass(frozen=True)
class Inv10AuditResult:
    verdict: str
    primary_code: str
    violations: List[str]
    target: str
    standard_axioms_only: bool
    transitive_nonstandard_axioms: List[str]
    theorem_count: int
    print_axioms_count: int
    merkle_root: str
    receipt_sha256: str
    module_version: str = MODULE_VERSION_INV10_V21

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _strip_lean_comments(source: str) -> str:
    out: List[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and source[i] == "-" and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if i + 1 < n and source[i] == "/" and source[i + 1] == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and source[i] == "-" and source[i + 1] == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(source[i])
        elif source[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def compute_transitive_axiom_closure(
    dep_graph: Mapping[str, Sequence[str]],
    direct_axioms: Mapping[str, Sequence[str]],
    root: str,
) -> Tuple[Set[str], Set[str]]:
    visited: Set[str] = set()
    axioms: Set[str] = set()
    queue: deque[str] = deque([root])
    while queue:
        node = queue.popleft()
        if node in visited:
            continue
        visited.add(node)
        for ax in direct_axioms.get(node, ()):
            axioms.add(str(ax))
        for nxt in dep_graph.get(node, ()):
            if nxt not in visited:
                queue.append(str(nxt))
    return visited, axioms


def audit_transitive_axiom_graph(
    dep_graph: Mapping[str, Sequence[str]],
    direct_axioms: Mapping[str, Sequence[str]],
    roots: Sequence[str],
    *,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    target: str = "<graph>",
) -> Inv10AuditResult:
    allowed = frozenset(allowed_axioms)
    violations: List[str] = []
    bad_axioms: Set[str] = set()
    leaf_payloads: List[bytes] = []

    if not roots:
        violations.append("REJECT_INV10_EMPTY_ROOTS")

    for root in sorted(set(roots)):
        visited, ax_set = compute_transitive_axiom_closure(dep_graph, direct_axioms, root)
        non_std = sorted(ax for ax in ax_set if ax not in allowed)
        if non_std:
            bad_axioms.update(non_std)
            if "REJECT_INV10_TRANSITIVE_AXIOM" not in violations:
                violations.append("REJECT_INV10_TRANSITIVE_AXIOM")
        leaf_payloads.append(
            canonical_json_bytes(
                {
                    "root": root,
                    "visited": sorted(visited),
                    "axioms": sorted(ax_set),
                    "nonstandard": non_std,
                }
            )
        )

    merkle_root = MerkleTree(leaf_payloads).root_hex if leaf_payloads else MerkleTree([b"empty"]).root_hex
    verdict = "ACCEPT" if not violations else "REJECT"
    primary_code = "INV10_PASS" if not violations else violations[0]
    receipt_body = canonical_json_bytes(
        {
            "target": target,
            "verdict": verdict,
            "primary_code": primary_code,
            "violations": violations,
            "transitive_nonstandard_axioms": sorted(bad_axioms),
            "merkle_root": merkle_root,
            "currency_policy": "USD",
        }
    )
    receipt_sha256 = hashlib.sha256(receipt_body).hexdigest()
    return Inv10AuditResult(
        verdict=verdict,
        primary_code=primary_code,
        violations=violations,
        target=target,
        standard_axioms_only=(len(bad_axioms) == 0 and verdict == "ACCEPT"),
        transitive_nonstandard_axioms=sorted(bad_axioms),
        theorem_count=len(set(roots)),
        print_axioms_count=len(set(roots)),
        merkle_root=merkle_root,
        receipt_sha256=receipt_sha256,
    )


def audit_lean_inv10_source(source: str, target: str = "<memory>.lean") -> Inv10AuditResult:
    clean = _strip_lean_comments(source)
    violations: List[str] = []
    nonstandard: Set[str] = set()

    theorems = _THEOREM_DECL_RE.findall(clean)
    custom_axioms = _CUSTOM_AXIOM_RE.findall(clean)
    printed_axioms = _PRINT_AXIOMS_RE.findall(clean)

    if not _AUTO_IMPLICIT_FALSE_RE.search(clean):
        violations.append("REJECT_MISSING_AUTO_IMPLICIT_FALSE")
    if _SORRY_RE.search(clean):
        violations.append("REJECT_LEAN_SORRY")
        nonstandard.add("sorryAx")
    if _TRUST_BYPASS_RE.search(clean):
        violations.append("REJECT_NATIVE_DECIDE_OFREDUCEBOOL")
        nonstandard.add("Lean.ofReduceBool")
    if custom_axioms:
        violations.append("REJECT_INV10_TRANSITIVE_AXIOM")
        nonstandard.update(custom_axioms)

    dep_graph: Dict[str, List[str]] = {}
    direct_axioms: Dict[str, List[str]] = {}
    for thm in theorems:
        dep_graph[thm] = [other for other in theorems if other != thm and re.search(rf"\b{re.escape(other)}\b", clean)]
        direct_axioms[thm] = [ax for ax in custom_axioms if re.search(rf"\b{re.escape(ax)}\b", clean)]

    if theorems:
        printed_set = set(printed_axioms)
        missing_print = [t for t in theorems if t not in printed_set]
        if missing_print:
            violations.append("REJECT_INV10_MISSING_PRINT_AXIOMS")
        for thm in theorems:
            _, trans_ax = compute_transitive_axiom_closure(dep_graph, direct_axioms, thm)
            for ax in trans_ax:
                if ax not in STANDARD_AXIOMS:
                    nonstandard.add(ax)
                    if "REJECT_INV10_TRANSITIVE_AXIOM" not in violations:
                        violations.append("REJECT_INV10_TRANSITIVE_AXIOM")

    src_sha = hashlib.sha256(source.encode("utf-8")).hexdigest()
    leaf_payloads = [
        canonical_json_bytes({"target": target, "source_sha256": src_sha, "theorems": sorted(set(theorems))}),
        canonical_json_bytes({"custom_axioms": sorted(set(custom_axioms)), "printed_axioms": sorted(set(printed_axioms))}),
    ]
    merkle_root = MerkleTree(leaf_payloads).root_hex
    verdict = "ACCEPT" if not violations else "REJECT"
    primary_code = "INV10_PASS" if not violations else violations[0]
    receipt_sha256 = hashlib.sha256(
        canonical_json_bytes(
            {
                "target": target,
                "verdict": verdict,
                "primary_code": primary_code,
                "violations": violations,
                "merkle_root": merkle_root,
                "currency_policy": "USD",
            }
        )
    ).hexdigest()
    return Inv10AuditResult(
        verdict=verdict,
        primary_code=primary_code,
        violations=violations,
        target=target,
        standard_axioms_only=(len(nonstandard) == 0 and verdict == "ACCEPT"),
        transitive_nonstandard_axioms=sorted(nonstandard),
        theorem_count=len(set(theorems)),
        print_axioms_count=len(set(printed_axioms)),
        merkle_root=merkle_root,
        receipt_sha256=receipt_sha256,
    )


def run_inv10_self_test() -> Dict[str, Any]:
    clean_res = audit_transitive_axiom_graph(
        dep_graph={"main_thm": ["lemma_a"], "lemma_a": ["lemma_b"], "lemma_b": []},
        direct_axioms={"main_thm": ["propext"], "lemma_a": ["Quot.sound"], "lemma_b": ["Classical.choice"]},
        roots=["main_thm"],
        target="selftest://clean_dag",
    )
    tainted_res = audit_transitive_axiom_graph(
        dep_graph={"main_thm": ["lemma_a"], "lemma_a": ["helper_hidden"], "helper_hidden": []},
        direct_axioms={"main_thm": ["propext"], "lemma_a": [], "helper_hidden": ["sorryAx"]},
        roots=["main_thm"],
        target="selftest://transitive_sorry",
    )
    cycle_res = audit_transitive_axiom_graph(
        dep_graph={"a": ["b"], "b": ["a", "c"], "c": []},
        direct_axioms={"a": [], "b": [], "c": ["CustomOracleAx"]},
        roots=["a"],
        target="selftest://cycle_custom_axiom",
    )
    ok = (
        clean_res.verdict == "ACCEPT"
        and tainted_res.verdict == "REJECT"
        and "sorryAx" in tainted_res.transitive_nonstandard_axioms
        and cycle_res.verdict == "REJECT"
        and "CustomOracleAx" in cycle_res.transitive_nonstandard_axioms
    )
    merkle_root = MerkleTree(
        [
            canonical_json_bytes(clean_res.to_dict()),
            canonical_json_bytes(tainted_res.to_dict()),
            canonical_json_bytes(cycle_res.to_dict()),
        ]
    ).root_hex
    payload = {
        "verdict": "ACCEPT" if ok else "REJECT",
        "primary_code": "INV10_SELFTEST_PASS" if ok else "REJECT_INV10_SELFTEST_FAIL",
        "violations": [] if ok else ["REJECT_INV10_SELFTEST_FAIL"],
        "cases": {
            "clean_dag": clean_res.to_dict(),
            "transitive_sorry": tainted_res.to_dict(),
            "cycle_custom_axiom": cycle_res.to_dict(),
        },
        "merkle_root": merkle_root,
        "module_version": MODULE_VERSION_INV10_V21,
        "currency_policy": "USD",
    }
    payload["receipt_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload
