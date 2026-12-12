# SPDX-License-Identifier: MIT
"""ProofGate Claim-Scope vs. File-Reality Auditor.

Distinguishes between:
1. In-scope soundness violations inside the import closure of claimed Lean root modules;
2. Excluded/experimental/legacy modules outside the claimed import closure;
3. Documentation/CI scope contradictions (e.g. claiming whole-directory cleanliness
   while excluding subtrees that contain live `axiom` or `sorry` declarations).
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any, Dict, List, Sequence, Set

from proofgate.lean_gate import strip_lean_comments_and_strings

_IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_AXIOM_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b")
_SORRY_RE = re.compile(r"\bsorry\b")


def parse_lean_imports(lean_src: str) -> List[str]:
    """Extract Lean module imports after stripping comments and string literals."""
    code, _ = strip_lean_comments_and_strings(lean_src)
    return _IMPORT_RE.findall(code)


def _module_to_relpath(repo_root: Path, module_name: str) -> str | None:
    parts = module_name.split(".")
    candidate = repo_root.joinpath(*parts).with_suffix(".lean")
    if candidate.is_file():
        return candidate.relative_to(repo_root).as_posix()
    return None


def compute_import_closure(repo_root: Path, root_modules: Sequence[str]) -> Set[str]:
    """Compute transitive local `.lean` import closure from `root_modules`."""
    if not repo_root.is_dir():
        raise ValueError(f"repo_root is not a directory: {repo_root}")
    visited: Set[str] = set()
    queue: List[str] = []
    for mod in root_modules:
        rel = mod if mod.endswith(".lean") else _module_to_relpath(repo_root, mod)
        if rel and (repo_root / rel).is_file() and rel not in visited:
            visited.add(rel)
            queue.append(rel)
    while queue:
        current = queue.pop(0)
        src = (repo_root / current).read_text(encoding="utf-8")
        for imp in parse_lean_imports(src):
            rel = _module_to_relpath(repo_root, imp)
            if rel and rel not in visited:
                visited.add(rel)
                queue.append(rel)
    return visited


def scan_lean_file_tokens(lean_src: str) -> Dict[str, List[int]]:
    """Return 1-based line numbers of live `axiom` declarations and `sorry` tokens."""
    code, _ = strip_lean_comments_and_strings(lean_src)
    axiom_lines: List[int] = []
    sorry_lines: List[int] = []
    for idx, line in enumerate(code.splitlines(), start=1):
        if _AXIOM_RE.search(line):
            axiom_lines.append(idx)
        if _SORRY_RE.search(line):
            sorry_lines.append(idx)
    return {"axiom": axiom_lines, "sorry": sorry_lines}


def scan_tree_axioms_and_sorry(repo_root: Path) -> Dict[str, Dict[str, List[int]]]:
    """Scan all `.lean` files under `repo_root` with comment/string stripping."""
    findings: Dict[str, Dict[str, List[int]]] = {}
    for path in sorted(repo_root.rglob("*.lean")):
        rel = path.relative_to(repo_root).as_posix()
        tokens = scan_lean_file_tokens(path.read_text(encoding="utf-8"))
        if tokens["axiom"] or tokens["sorry"]:
            findings[rel] = tokens
    return findings


def _is_under_excluded_dir(rel_path: str, excluded_dirs: Sequence[str]) -> bool:
    norm = rel_path.lstrip("./")
    for ed in excluded_dirs:
        prefix = ed.strip("/") + "/"
        if norm.startswith(prefix) or norm == ed.strip("/"):
            return True
    return False


def audit_claim_scope_vs_reality(
    repo_root: Path,
    claimed_roots: Sequence[str],
    excluded_dirs: Sequence[str] = (),
    readme_claims_whole_tree_zero: bool = False,
) -> Dict[str, Any]:
    """Audit claimed root import closure vs. whole-tree Lean file reality."""
    closure = compute_import_closure(repo_root, claimed_roots)
    tree_findings = scan_tree_axioms_and_sorry(repo_root)

    in_scope_violations: Dict[str, Dict[str, List[int]]] = {}
    excluded_scope_findings: Dict[str, Dict[str, List[int]]] = {}
    unclaimed_unexcluded_findings: Dict[str, Dict[str, List[int]]] = {}

    for rel, tokens in tree_findings.items():
        if rel in closure:
            in_scope_violations[rel] = tokens
        elif _is_under_excluded_dir(rel, excluded_dirs):
            excluded_scope_findings[rel] = tokens
        else:
            unclaimed_unexcluded_findings[rel] = tokens

    in_scope_axiom_count = sum(len(v["axiom"]) for v in in_scope_violations.values())
    in_scope_sorry_count = sum(len(v["sorry"]) for v in in_scope_violations.values())
    excluded_axiom_count = sum(len(v["axiom"]) for v in excluded_scope_findings.values())
    excluded_sorry_count = sum(len(v["sorry"]) for v in excluded_scope_findings.values())

    scope_contradiction = bool(readme_claims_whole_tree_zero and excluded_scope_findings)

    if in_scope_violations:
        verdict = "IN_SCOPE_VIOLATION"
    elif scope_contradiction:
        verdict = "CORE_CLEAN_SCOPE_CONTRADICTION"
    elif excluded_scope_findings:
        verdict = "CORE_CLEAN_WITH_EXCLUDED_EXPERIMENTAL"
    else:
        verdict = "CLEAN"

    payload: Dict[str, Any] = {
        "verdict": verdict,
        "claimed_roots": list(claimed_roots),
        "import_closure_count": len(closure),
        "import_closure": sorted(closure),
        "in_scope_axiom_count": in_scope_axiom_count,
        "in_scope_sorry_count": in_scope_sorry_count,
        "excluded_axiom_count": excluded_axiom_count,
        "excluded_sorry_count": excluded_sorry_count,
        "in_scope_violations": in_scope_violations,
        "excluded_scope_findings": excluded_scope_findings,
        "unclaimed_unexcluded_findings": unclaimed_unexcluded_findings,
        "scope_contradiction": scope_contradiction,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    payload["receipt_sha256"] = digest
    return payload
