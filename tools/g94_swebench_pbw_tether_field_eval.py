# SPDX-License-Identifier: MIT
"""ProofGate G94 Field Evaluation on Real SWE-bench Verified Patches (Shen et al. 2611.33639v1).

Downloads and SHA-256-verifies the 90 real agent-written Django patches from:
- Shen, Zhang, and Wang (2026), arXiv:2611.33639v1
  https://github.com/trustmybot/research-artifacts/tree/cr-effort-claude-5.5-v1.2/papers/cr-effort-claude-5.5
- Public SWE-bench Verified agent submissions:
  https://swe-bench-submissions.s3.amazonaws.com/verified/{agent_id}/logs/{instance_id}/patch.diff
- SWE-bench Verified base_commit metadata (princeton-nlp/SWE-bench_Verified)
  and base Django Python files at base_commit.

Runs proofgate.g94_pbw_tether_catpart_vendi_gate (PBW-01..06 + Tether Stateful IFC)
in both differential (patch-introduced) and full-patched-file modes, saving JSON and
CSV outputs under results/. Zero external dependencies (Python stdlib only). Zero ASCII 36.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import hashlib
import importlib.util
import json
import re
import sys
import urllib.request
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from proofgate.g94_pbw_tether_catpart_vendi_gate import (  # noqa: E402
        Finding,
        analyze_tether_stateful_ifc,
        detect_pbw_defects,
    )
except ImportError:
    _mod_path = ROOT / "proofgate" / "g94_pbw_tether_catpart_vendi_gate.py"
    _spec = importlib.util.spec_from_file_location(
        "g94_pbw_tether_catpart_vendi_gate", _mod_path
    )
    if _spec is None or _spec.loader is None:
        raise
    _g94_mod = importlib.util.module_from_spec(_spec)
    sys.modules["g94_pbw_tether_catpart_vendi_gate"] = _g94_mod
    _spec.loader.exec_module(_g94_mod)
    Finding = _g94_mod.Finding
    analyze_tether_stateful_ifc = _g94_mod.analyze_tether_stateful_ifc
    detect_pbw_defects = _g94_mod.detect_pbw_defects

USER_AGENT = (
    "Mozilla/5.0 (compatible; ProofGate-G94-FieldEval/1.0; "
    "+https://github.com/alpalbayrak91-boop/proofgate)"
)
LABELS_CSV_URL = (
    "https://raw.githubusercontent.com/trustmybot/research-artifacts/"
    "cr-effort-claude-5.5-v1.2/papers/cr-effort-claude-5.5/artifact/data/labels.csv"
)
SWEBENCH_PATCH_URL_TMPL = (
    "https://swe-bench-submissions.s3.amazonaws.com/verified/"
    "{agent_id}/logs/{instance_id}/patch.diff"
)
DJANGO_RAW_URL_TMPL = "https://raw.githubusercontent.com/django/django/{base_commit}/{path}"

CSV_FIELDNAMES = [
    "instance_id",
    "agent_id",
    "patch_sha256",
    "original_label",
    "corrected_label",
    "label_rule",
    "py_files_touched",
    "new_py_files",
    "diff_verdict",
    "diff_pbw_count",
    "diff_ifc_count",
    "diff_max_taint",
    "diff_rules",
    "full_verdict",
    "full_pbw_count",
    "full_ifc_count",
    "full_max_taint",
    "full_rules",
]


def parse_unified_diff(diff_text: str) -> List[Dict[str, Any]]:
    """Split a git unified diff into per-file hunk structures."""
    blocks = re.split(r"(?=^diff --git )", diff_text, flags=re.M)
    files: List[Dict[str, Any]] = []
    for blk in blocks:
        if not blk.startswith("diff --git "):
            continue
        lines = blk.splitlines(keepends=True)
        match = re.match(r"^diff --git a/(.+?) b/(.+?)\r?\n?\Z", lines[0])
        if not match:
            continue
        a_path, b_path = match.group(1), match.group(2)
        header_window = lines[1:6]
        is_new = any(
            ln.startswith("new file mode") or ln.startswith("--- /dev/null")
            for ln in header_window
        )
        is_deleted = any(
            ln.startswith("deleted file mode") or ln.startswith("+++ /dev/null")
            for ln in header_window
        )
        hunks: List[Tuple[int, int, int, int, List[str]]] = []
        i = 0
        while i < len(lines):
            hm = re.match(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", lines[i])
            if hm:
                old_start = int(hm.group(1))
                old_cnt = int(hm.group(2)) if hm.group(2) is not None else 1
                new_start = int(hm.group(3))
                new_cnt = int(hm.group(4)) if hm.group(4) is not None else 1
                i += 1
                hlines: List[str] = []
                while (
                    i < len(lines)
                    and not lines[i].startswith("@@ ")
                    and not lines[i].startswith("diff --git ")
                ):
                    if lines[i].startswith((" ", "+", "-", "\\")):
                        hlines.append(lines[i])
                    i += 1
                hunks.append((old_start, old_cnt, new_start, new_cnt, hlines))
            else:
                i += 1
        files.append(
            {
                "a_path": a_path,
                "b_path": b_path,
                "is_new": is_new,
                "is_deleted": is_deleted,
                "hunks": hunks,
            }
        )
    return files


def apply_hunks(
    base_text: str,
    hunks: Sequence[Tuple[int, int, int, int, Sequence[str]]],
    is_new: bool,
) -> Tuple[str, bool]:
    """Apply parsed unified diff hunks to base_text (or build new file content)."""
    if is_new:
        out: List[str] = []
        for _, _, _, _, hlines in hunks:
            for hl in hlines:
                if hl.startswith("+"):
                    out.append(hl[1:])
        return "".join(out), True

    base_lines = base_text.splitlines(keepends=True)
    out = []
    idx = 0
    ok = True
    for old_start, _old_cnt, _new_start, _new_cnt, hlines in hunks:
        target_idx = max(0, old_start - 1)
        if target_idx > len(base_lines):
            ok = False
            break
        out.extend(base_lines[idx:target_idx])
        idx = target_idx
        for hl in hlines:
            if hl.startswith(" "):
                if idx < len(base_lines):
                    out.append(base_lines[idx])
                    idx += 1
                else:
                    out.append(hl[1:])
            elif hl.startswith("-"):
                if idx < len(base_lines):
                    idx += 1
            elif hl.startswith("+"):
                out.append(hl[1:])
    out.extend(base_lines[idx:])
    return "".join(out), ok


def evaluate_file_pair(
    file_path: str,
    base_source: str,
    patched_source: str,
    is_new_file: bool,
) -> Dict[str, Any]:
    """Run PBW-01..06 and Tether IFC on base vs patched Python source."""
    if is_new_file:
        base_pbw: List[Finding] = []
        base_taint = 0
        base_ifc: List[Finding] = []
    else:
        base_pbw = detect_pbw_defects(base_source)
        base_taint, base_ifc = analyze_tether_stateful_ifc(base_source)

    after_pbw = detect_pbw_defects(patched_source)
    after_taint, after_ifc = analyze_tether_stateful_ifc(patched_source)

    diff_pbw: List[Dict[str, Any]] = []
    new_pbw_counts = Counter(
        (f.rule_id, f.severity, f.message) for f in after_pbw
    ) - Counter((f.rule_id, f.severity, f.message) for f in base_pbw)
    for (rid, sev, msg), cnt in sorted(new_pbw_counts.items()):
        for _ in range(cnt):
            diff_pbw.append(
                {
                    "file": file_path,
                    "is_new_file": is_new_file,
                    "rule_id": rid,
                    "severity": sev,
                    "message": msg,
                }
            )

    diff_ifc: List[Dict[str, Any]] = []
    new_ifc_counts = Counter(
        (f.rule_id, f.severity, f.message) for f in after_ifc
    ) - Counter((f.rule_id, f.severity, f.message) for f in base_ifc)
    for (rid, sev, msg), cnt in sorted(new_ifc_counts.items()):
        for _ in range(cnt):
            diff_ifc.append(
                {
                    "file": file_path,
                    "is_new_file": is_new_file,
                    "rule_id": rid,
                    "severity": sev,
                    "message": msg,
                }
            )

    full_pbw = [
        {
            "file": file_path,
            "rule_id": f.rule_id,
            "severity": f.severity,
            "line": f.line,
            "message": f.message,
        }
        for f in after_pbw
    ]
    full_ifc = [
        {
            "file": file_path,
            "rule_id": f.rule_id,
            "severity": f.severity,
            "line": f.line,
            "message": f.message,
        }
        for f in after_ifc
    ]

    diff_taint = after_taint if (after_taint > base_taint or diff_ifc) else 0
    return {
        "diff_pbw": diff_pbw,
        "diff_ifc": diff_ifc,
        "diff_taint": diff_taint,
        "full_pbw": full_pbw,
        "full_ifc": full_ifc,
        "full_taint": after_taint,
    }


def compute_summary_metrics(
    records: Sequence[Dict[str, Any]],
    mode_key: str,
    label_col: str,
) -> Dict[str, Any]:
    """Compute pass rate, IFC violation count, confusion matrix, and balanced accuracy."""
    n = len(records)
    if n == 0:
        raise ValueError("records must be non-empty")
    acc = sum(1 for x in records if x[f"{mode_key}_verdict"] == "ACCEPT")
    rej = n - acc
    pbw_tot = sum(int(x[f"{mode_key}_pbw_count"]) for x in records)
    ifc_tot = sum(int(x[f"{mode_key}_ifc_count"]) for x in records)
    ifc_patches = sum(1 for x in records if int(x[f"{mode_key}_ifc_count"]) > 0)

    tp = sum(
        1
        for x in records
        if x[label_col] == "wrong" and x[f"{mode_key}_verdict"] == "REJECT"
    )
    fn = sum(
        1
        for x in records
        if x[label_col] == "wrong" and x[f"{mode_key}_verdict"] == "ACCEPT"
    )
    fp = sum(
        1
        for x in records
        if x[label_col] == "correct" and x[f"{mode_key}_verdict"] == "REJECT"
    )
    tn = sum(
        1
        for x in records
        if x[label_col] == "correct" and x[f"{mode_key}_verdict"] == "ACCEPT"
    )
    fs = fn / (tp + fn) if (tp + fn) else 0.0
    fa = fp / (fp + tn) if (fp + tn) else 0.0
    prec = tp / (tp + fp) if (tp + fp) else 0.0
    rec = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
    bal_acc = 0.5 * ((1.0 - fs) + (1.0 - fa))

    rule_patch_counts: Counter[str] = Counter()
    for x in records:
        for rid in x[f"{mode_key}_rules"]:
            rule_patch_counts[rid] += 1

    return {
        "n_patches": n,
        "pass_count": acc,
        "reject_count": rej,
        "pass_rate": round(acc / n, 6),
        "reject_rate": round(rej / n, 6),
        "pbw_finding_count": pbw_tot,
        "ifc_violation_count": ifc_tot,
        "ifc_violation_patch_count": ifc_patches,
        "confusion": {"tp": tp, "fn": fn, "fp": fp, "tn": tn},
        "false_success_rate": round(fs, 6),
        "false_alarm_rate": round(fa, 6),
        "precision": round(prec, 6),
        "recall": round(rec, 6),
        "f1": round(f1, 6),
        "balanced_accuracy": round(bal_acc, 6),
        "rule_patch_counts": dict(sorted(rule_patch_counts.items())),
    }


def _http_get(url: str, timeout: int = 25) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def run_field_evaluation(
    cache_dir: Path,
    out_dir: Path,
    base_commits_file: Path,
) -> Dict[str, Any]:
    """Download dataset (cached), run PBW-01..06 + Tether IFC, and write JSON/CSV."""
    cache_dir.mkdir(parents=True, exist_ok=True)
    patches_dir = cache_dir / "patches"
    base_dir = cache_dir / "base_files"
    patches_dir.mkdir(parents=True, exist_ok=True)
    base_dir.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=True, exist_ok=True)

    labels_path = cache_dir / "labels.csv"
    if not labels_path.exists():
        labels_path.write_bytes(_http_get(LABELS_CSV_URL))
    with labels_path.open("r", encoding="utf-8") as fh:
        main_rows = [r for r in csv.DictReader(fh) if r["set"] == "main"]

    base_commits = json.loads(base_commits_file.read_text(encoding="utf-8"))

    def _fetch_patch(row: Dict[str, str]) -> bool:
        inst, agent = row["instance_id"], row["agent_id"]
        outp = patches_dir / f"{inst}__{agent}.diff"
        if not outp.exists():
            url = SWEBENCH_PATCH_URL_TMPL.format(agent_id=agent, instance_id=inst)
            outp.write_bytes(_http_get(url))
        return hashlib.sha256(outp.read_bytes()).hexdigest() == row["patch_sha256"]

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        sha_matches = sum(1 for ok in pool.map(_fetch_patch, main_rows) if ok)

    needed_base: set[Tuple[str, str, str]] = set()
    for r in main_rows:
        inst, agent = r["instance_id"], r["agent_id"]
        diff_text = (patches_dir / f"{inst}__{agent}.diff").read_text(
            encoding="utf-8", errors="replace"
        )
        for fp in parse_unified_diff(diff_text):
            if fp["b_path"].endswith(".py") and not fp["is_new"] and not fp["is_deleted"]:
                needed_base.add((inst, base_commits[inst], fp["a_path"]))

    def _fetch_base(item: Tuple[str, str, str]) -> bool:
        inst, bc, fpath = item
        outp = base_dir / f"{inst}__{fpath.replace('/', '__')}"
        if outp.exists():
            return True
        url = DJANGO_RAW_URL_TMPL.format(base_commit=bc, path=fpath)
        outp.write_bytes(_http_get(url))
        return True

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        list(pool.map(_fetch_base, sorted(needed_base)))

    records: List[Dict[str, Any]] = []
    mod_py = 0
    new_py = 0
    missing_base = 0
    apply_fail = 0

    for r in main_rows:
        inst, agent = r["instance_id"], r["agent_id"]
        diff_text = (patches_dir / f"{inst}__{agent}.diff").read_text(
            encoding="utf-8", errors="replace"
        )
        parsed = parse_unified_diff(diff_text)
        diff_pbw_all: List[Dict[str, Any]] = []
        diff_ifc_all: List[Dict[str, Any]] = []
        full_pbw_all: List[Dict[str, Any]] = []
        full_ifc_all: List[Dict[str, Any]] = []
        diff_max_taint = 0
        full_max_taint = 0
        py_count = 0
        new_count = 0

        for fp in parsed:
            if not fp["b_path"].endswith(".py") or fp["is_deleted"]:
                continue
            py_count += 1
            if fp["is_new"]:
                new_py += 1
                new_count += 1
                base_src = ""
                patched_src, ok = apply_hunks("", fp["hunks"], True)
            else:
                mod_py += 1
                bp = base_dir / f"{inst}__{fp['a_path'].replace('/', '__')}"
                if not bp.exists():
                    missing_base += 1
                    continue
                base_src = bp.read_text(encoding="utf-8", errors="replace")
                patched_src, ok = apply_hunks(base_src, fp["hunks"], False)
            if not ok:
                apply_fail += 1
            ev = evaluate_file_pair(fp["b_path"], base_src, patched_src, fp["is_new"])
            diff_pbw_all.extend(ev["diff_pbw"])
            diff_ifc_all.extend(ev["diff_ifc"])
            full_pbw_all.extend(ev["full_pbw"])
            full_ifc_all.extend(ev["full_ifc"])
            diff_max_taint = max(diff_max_taint, ev["diff_taint"])
            full_max_taint = max(full_max_taint, ev["full_taint"])

        diff_all = diff_pbw_all + diff_ifc_all
        full_all = full_pbw_all + full_ifc_all
        records.append(
            {
                "instance_id": inst,
                "agent_id": agent,
                "patch_sha256": r["patch_sha256"],
                "original_label": r["original_label"],
                "corrected_label": r["label"],
                "label_rule": r["rule"],
                "py_files_touched": py_count,
                "new_py_files": new_count,
                "diff_verdict": (
                    "REJECT" if any(f["severity"] == "error" for f in diff_all) else "ACCEPT"
                ),
                "diff_pbw_count": len(diff_pbw_all),
                "diff_ifc_count": len(diff_ifc_all),
                "diff_max_taint": diff_max_taint,
                "diff_rules": sorted({f["rule_id"] for f in diff_all}),
                "diff_findings": diff_all,
                "full_verdict": (
                    "REJECT" if any(f["severity"] == "error" for f in full_all) else "ACCEPT"
                ),
                "full_pbw_count": len(full_pbw_all),
                "full_ifc_count": len(full_ifc_all),
                "full_max_taint": full_max_taint,
                "full_rules": sorted({f["rule_id"] for f in full_all}),
            }
        )

    diff_corr = compute_summary_metrics(records, "diff", "corrected_label")
    payload: Dict[str, Any] = {
        "schema_version": "g94-swebench-field-eval-v1",
        "paket_kodu": "EYLEM-9749-12011950",
        "source_paper": {
            "title": (
                "How Much Effort Does an AI Code Reviewer Need? "
                "Evidence from Claude 5.5 Models on Plausible-but-Wrong Patches"
            ),
            "authors": "Zax Shen, Hanling Zhang, Zixu Wang",
            "arxiv_id": "2611.33639v1",
            "arxiv_url": "https://arxiv.org/abs/2611.33639",
            "artifact_repo": (
                "https://github.com/trustmybot/research-artifacts/"
                "tree/cr-effort-claude-5.5-v1.2/papers/cr-effort-claude-5.5"
            ),
            "labels_csv_url": LABELS_CSV_URL,
            "patches_source_pattern": SWEBENCH_PATCH_URL_TMPL,
            "base_commits_source": "https://huggingface.co/datasets/princeton-nlp/SWE-bench_Verified",
        },
        "dataset_verification": {
            "main_patch_count": len(records),
            "distinct_instances": len({x["instance_id"] for x in records}),
            "distinct_agents": len({x["agent_id"] for x in records}),
            "sha256_exact_matches": sha_matches,
            "modified_py_files": mod_py,
            "new_py_files": new_py,
            "total_py_files_evaluated": mod_py + new_py,
            "missing_base_files": missing_base,
            "diff_apply_failures": apply_fail,
            "corrected_label_split": {
                "wrong": sum(1 for x in records if x["corrected_label"] == "wrong"),
                "correct": sum(1 for x in records if x["corrected_label"] == "correct"),
            },
            "original_label_split": {
                "wrong": sum(1 for x in records if x["original_label"] == "wrong"),
                "correct": sum(1 for x in records if x["original_label"] == "correct"),
            },
        },
        "summary_metrics": {
            "differential_patch_introduced_corrected_labels": diff_corr,
            "differential_patch_introduced_original_labels": compute_summary_metrics(
                records, "diff", "original_label"
            ),
            "full_patched_file_corrected_labels": compute_summary_metrics(
                records, "full", "corrected_label"
            ),
            "full_patched_file_original_labels": compute_summary_metrics(
                records, "full", "original_label"
            ),
        },
        "shen_et_al_reference_baselines_corrected_labels": {
            "opus_5_5_low": {
                "false_success": 0.67,
                "false_alarm": 0.06,
                "balanced_accuracy": 0.635,
                "mean_cost_usd": 0.0441,
            },
            "opus_5_5_medium": {
                "false_success": 0.47,
                "false_alarm": 0.06,
                "balanced_accuracy": 0.735,
                "mean_cost_usd": 0.0946,
            },
            "opus_5_5_high": {
                "false_success": 0.45,
                "false_alarm": 0.06,
                "balanced_accuracy": 0.744,
                "mean_cost_usd": 0.1202,
            },
            "sonnet_5_5_high": {
                "false_success": 0.49,
                "false_alarm": 0.09,
                "balanced_accuracy": 0.712,
                "mean_cost_usd": 0.0470,
            },
            "haiku_5_5_high": {
                "false_success": 0.51,
                "false_alarm": 0.11,
                "balanced_accuracy": 0.688,
                "mean_cost_usd": 0.0078,
            },
            "proofgate_g94_static_diff": {
                "false_success": diff_corr["false_success_rate"],
                "false_alarm": diff_corr["false_alarm_rate"],
                "balanced_accuracy": diff_corr["balanced_accuracy"],
                "mean_cost_usd": 0.0,
            },
        },
        "records": records,
    }

    json_path = out_dir / "g94_swebench_verified_shen2611_field_eval.json"
    json_str = json.dumps(payload, indent=2, ensure_ascii=True) + "\n"
    if chr(36) in json_str:
        raise ValueError("ASCII 36 forbidden in JSON output")
    json_path.write_text(json_str, encoding="utf-8")

    csv_path = out_dir / "g94_swebench_verified_shen2611_field_eval.csv"
    with csv_path.open("w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=CSV_FIELDNAMES)
        writer.writeheader()
        for rec in records:
            row = {
                k: rec[k]
                for k in CSV_FIELDNAMES
                if k not in ("diff_rules", "full_rules")
            }
            row["diff_rules"] = ";".join(rec["diff_rules"])
            row["full_rules"] = ";".join(rec["full_rules"])
            writer.writerow(row)

    csv_str = csv_path.read_text(encoding="utf-8")
    if chr(36) in csv_str:
        raise ValueError("ASCII 36 forbidden in CSV output")
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run ProofGate G94 PBW-01..06 + Tether IFC field eval on Shen et al. 2611.33639v1."
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=Path("/tmp/g94_swebench_shen2611_cache"),
        help="Cache directory for downloaded diffs and base Django files.",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=ROOT / "results",
        help="Output directory for JSON and CSV results.",
    )
    parser.add_argument(
        "--base-commits",
        type=Path,
        default=ROOT / "results" / "g94_swebench_verified_base_commits.json",
        help="JSON mapping of SWE-bench Verified instance_id to Django base_commit.",
    )
    args = parser.parse_args(argv)
    payload = run_field_evaluation(args.cache_dir, args.out_dir, args.base_commits)
    diff_m = payload["summary_metrics"]["differential_patch_introduced_corrected_labels"]
    full_m = payload["summary_metrics"]["full_patched_file_corrected_labels"]
    print(
        f"DIFF (n={diff_m['n_patches']}): pass_rate={diff_m['pass_rate']:.4f} "
        f"({diff_m['pass_count']}/{diff_m['n_patches']}), "
        f"pbw={diff_m['pbw_finding_count']}, ifc={diff_m['ifc_violation_count']}"
    )
    print(
        f"FULL (n={full_m['n_patches']}): pass_rate={full_m['pass_rate']:.4f} "
        f"({full_m['pass_count']}/{full_m['n_patches']}), "
        f"pbw={full_m['pbw_finding_count']}, ifc={full_m['ifc_violation_count']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
