# SPDX-License-Identifier: MIT
"""ProofGate G98 v1.0.0: GIVO Input-Provenance Pre-Gate, AST Placebo Detector & PEP-263 SPDX Verifier.

Synthesizes arXiv:2612.05155v1 (Garbage In, Verified Out) and arXiv:2612.06202v1 (Compose)
into a zero-dependency Python AST static verifier, runtime provenance envelope guard,
and OASIS SARIF v2.1.0 emitter (zero ASCII-36 characters, KURAL-3 compliant).
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import dataclasses
import hashlib
import pathlib
import re
from typing import Any, Dict, List, Sequence, Tuple

G98_VERSION = "1.0.0"
PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"
PROVENANCE_OK_CODE = "PROVENANCE_VERIFIED_OK"

_PEP263_RE = re.compile(r"^[ \t\f]*#.*?coding[:=][ \t]*([-_.a-zA-Z0-9]+)")
_COMPLIANCE_SUFFIXES = ("_CODE", "_GUARD", "_SUSPECT", "_SENTINEL", "_STATUS", "_POLICY")


@dataclasses.dataclass(frozen=True)
class ProvenanceEnvelopeVerdict:
    status: str
    should_mutate: bool
    observed_sha256: str
    root_origin_match: bool
    hash_match: bool

    def to_dict(self) -> Dict[str, Any]:
        return dataclasses.asdict(self)


def verify_input_provenance_envelope(
    payload_bytes: bytes,
    expected_sha256: str,
    declared_root: str = "",
    observed_root: str = "",
) -> ProvenanceEnvelopeVerdict:
    """Pre-gates verifier/remediation mutation on cryptographic digest and root-origin parity."""
    observed = hashlib.sha256(payload_bytes).hexdigest()
    exp_norm = expected_sha256.strip().lower()
    hash_ok = bool(exp_norm) and observed == exp_norm
    if declared_root or observed_root:
        root_ok = pathlib.PurePosixPath(declared_root.strip() or "/") == pathlib.PurePosixPath(
            observed_root.strip() or "/"
        )
    else:
        root_ok = True
    if not (hash_ok and root_ok):
        return ProvenanceEnvelopeVerdict(
            status=PROVENANCE_SUSPECT_CODE,
            should_mutate=False,
            observed_sha256=observed,
            root_origin_match=root_ok,
            hash_match=hash_ok,
        )
    return ProvenanceEnvelopeVerdict(
        status=PROVENANCE_OK_CODE,
        should_mutate=True,
        observed_sha256=observed,
        root_origin_match=True,
        hash_match=True,
    )


def insert_spdx_header_pep263_safe(lines: Sequence[str], spdx_id: str = "MIT") -> List[str]:
    """Inserts SPDX-License-Identifier without displacing line-1 shebang or line-1/2 PEP 263 cookie."""
    head = "".join(lines[:6])
    if "SPDX-License-Identifier:" in head:
        return list(lines)
    tag = f"# SPDX-License-Identifier: {spdx_id}\n"
    src_lines = list(lines)
    if not src_lines:
        return [tag]
    if src_lines[0].startswith("#!"):
        if len(src_lines) > 1 and _PEP263_RE.match(src_lines[1]):
            return [src_lines[0], src_lines[1], tag] + src_lines[2:]
        return [src_lines[0], tag] + src_lines[1:]
    if _PEP263_RE.match(src_lines[0]):
        return [src_lines[0], tag] + src_lines[1:]
    return [tag] + src_lines


def verify_pep263_and_spdx_head(source_text: str) -> Dict[str, Any]:
    """Verifies SPDX presence in top 6 lines and ensures any PEP 263 cookie sits on line 1 or 2."""
    raw_lines = source_text.splitlines()
    spdx_line = None
    displaced_cookie_line = None
    for idx, ln in enumerate(raw_lines[:6], start=1):
        if "SPDX-License-Identifier:" in ln and spdx_line is None:
            spdx_line = idx
        if _PEP263_RE.match(ln) and idx > 2:
            displaced_cookie_line = idx
    return {
        "has_spdx": spdx_line is not None,
        "spdx_line": spdx_line,
        "displaced_pep263_line": displaced_cookie_line,
        "pep263_valid": displaced_cookie_line is None,
    }


def detect_dead_provenance_placebos(py_source: str, filename: str = "<memory>") -> List[Dict[str, Any]]:
    """Rule PG-GIVO-01: Flags top-level compliance/provenance constants with 0 AST Load references and not in __all__."""
    tree = ast.parse(py_source, filename=filename)
    top_stores: Dict[str, int] = {}
    load_counts: Dict[str, int] = {}
    exported: set[str] = set()

    for stmt in tree.body:
        if isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "__all__":
                    if isinstance(stmt.value, (ast.List, ast.Tuple, ast.Set)):
                        for elt in stmt.value.elts:
                            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                exported.add(elt.value)
                elif (
                    isinstance(tgt, ast.Name)
                    and tgt.id.isupper()
                    and any(tgt.id.endswith(s) for s in _COMPLIANCE_SUFFIXES)
                ):
                    top_stores[tgt.id] = getattr(stmt, "lineno", 1)
        elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
            if stmt.target.id == "__all__" and isinstance(stmt.value, (ast.List, ast.Tuple, ast.Set)):
                for elt in stmt.value.elts:
                    if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                        exported.add(elt.value)

    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            load_counts[node.id] = load_counts.get(node.id, 0) + 1

    findings: List[Dict[str, Any]] = []
    for sym, lineno in sorted(top_stores.items()):
        loads = load_counts.get(sym, 0)
        if loads == 0 and sym not in exported:
            findings.append({
                "rule_id": "PG-GIVO-01",
                "file": filename,
                "line": lineno,
                "symbol": sym,
                "load_count": 0,
                "message": f"Vacuous unreferenced compliance constant {sym} (store without AST load or __all__ export).",
            })
    return findings


def cluster_structural_remediation_hunks(hunks: Sequence[Tuple[str, str]]) -> Dict[str, Any]:
    """arXiv:2612.06202v1 (Compose): Normalizes file-local line numbers to cluster identical AST/header edits."""
    clusters: Dict[str, List[str]] = {}
    for file_path, diff_text in hunks:
        norm_lines = []
        for ln in diff_text.splitlines():
            if ln.startswith(("--- ", "+++ ", "@@ ")):
                continue
            if ln.startswith(("+", "-")):
                norm_lines.append(ln)
        sig = hashlib.sha256("\n".join(norm_lines).encode("utf-8")).hexdigest()[:16]
        clusters.setdefault(sig, []).append(file_path)
    total = len(hunks)
    k = len(clusters)
    reduction_pct = round(100.0 * (total - k) / total, 2) if total > 0 else 0.0
    return {
        "occurrence_count": total,
        "cluster_count": k,
        "reduction_pct": reduction_pct,
        "clusters": {sig: sorted(paths) for sig, paths in sorted(clusters.items())},
    }


def export_g98_sarif_v210(findings: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Emits OASIS SARIF v2.1.0 report with zero ASCII-36 characters."""
    results = []
    for item in findings:
        results.append({
            "ruleId": str(item.get("rule_id", "PG-GIVO-01")),
            "level": "error",
            "message": {"text": str(item.get("message", "")).replace(chr(36), "USD")},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(str(item.get("file", "unknown.py")))},
                    "region": {"startLine": int(item.get("line", 1))},
                }
            }],
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-G98-GIVO-Compose",
                    "version": G98_VERSION,
                    "rules": [{
                        "id": "PG-GIVO-01",
                        "shortDescription": {"text": "Vacuous unreferenced compliance/provenance constant"},
                    }],
                }
            },
            "results": results,
        }],
    }


__all__ = [
    "G98_VERSION",
    "PROVENANCE_OK_CODE",
    "PROVENANCE_SUSPECT_CODE",
    "ProvenanceEnvelopeVerdict",
    "cluster_structural_remediation_hunks",
    "detect_dead_provenance_placebos",
    "export_g98_sarif_v210",
    "insert_spdx_header_pep263_safe",
    "verify_input_provenance_envelope",
    "verify_pep263_and_spdx_head",
]
