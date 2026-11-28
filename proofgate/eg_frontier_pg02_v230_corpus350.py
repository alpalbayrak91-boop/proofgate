"""PG-02 v2.3.1 ODeSSy Cache, Manifest SHA-256 Reconciler, Unified 350-Theorem Corpus Evaluator & SARIF Exporter.

Closes live defects:
  - PG02-V231-D1: Python 3.11 PEP-701 f-string backslash SyntaxError in _intra_filo_alpha_key.
  - PG02-V231-D2: Silent 150 -> 2 row drop & standalone/package Merkle divergence on canonical pg02_filo_v1_part1/2.jsonl.
  - PG02-V231-D3: Stale SHA-256 manifest drift across pg02_filo_v23_manifest.json and regression report.
Zero ASCII-36 bytes (chr(36) == 0); Python 3.10-3.12 pure stdlib compatible.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
import pathlib
import re
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set

try:
    from .eg_frontier_pg02_v230_ops import (
        CLOSED_DEADEND_V231,
        COST_USD,
        HARD200_CLEAN_20_SLICES,
        MODULE_VERSION,
        _pkg_audit_pg02_hygiene,
        _split_anon_sig_colon,
        anonymize_lean_declaration_name,
        assert_kural3_zero_chr36,
        audit_pg02_hygiene_standalone,
        canonical_json_bytes_v230,
        compute_rfc6962_merkle_root_hex,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        normalize_eg_sarif_uri,
        strict_json_loads_eg,
    )
    from .eg_frontier_pg02_v230_classifier import classify_pg02_pair_identifier_blind
except ImportError:
    from eg_frontier_pg02_v230_ops import (  # type: ignore[no-redef]
        CLOSED_DEADEND_V231,
        COST_USD,
        HARD200_CLEAN_20_SLICES,
        MODULE_VERSION,
        _pkg_audit_pg02_hygiene,
        _split_anon_sig_colon,
        anonymize_lean_declaration_name,
        assert_kural3_zero_chr36,
        audit_pg02_hygiene_standalone,
        canonical_json_bytes_v230,
        compute_rfc6962_merkle_root_hex,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        normalize_eg_sarif_uri,
        strict_json_loads_eg,
    )
    from eg_frontier_pg02_v230_classifier import classify_pg02_pair_identifier_blind  # type: ignore[no-redef]

_WS_RE = re.compile(r"\s+")
_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")


def _embed_theorem_for_vas(rec: Mapping[str, Any]) -> List[float]:
    stmt = anonymize_lean_declaration_name(str(rec.get("lean_statement") or ""))
    inf = str(rec.get("informal_statement") or "").lower()
    dom_kws = (
        "ring", "ideal", "group", "sylow", "field", "galois", "compact", "open",
        "connected", "metric", "measure", "integral", "probability", "martingale",
        "hilbert", "banach", "norm", "prime", "polynomial", "matrix", "cardinal",
        "category", "convex", "deriv",
    )
    vec = [0.05] * 32
    for idx, kw in enumerate(dom_kws):
        if kw in inf or kw in stmt.lower():
            vec[idx] += 1.0
    vec[24] += 0.45 * min(4, stmt.count("\u2200"))
    vec[25] += 0.45 * min(4, stmt.count("\u2203") + stmt.count("Exists"))
    vec[26] += 0.40 * min(4, stmt.count("\u2192"))
    vec[27] += 0.55 * min(3, stmt.count("\u2194"))
    vec[28] += 0.40 * min(4, stmt.count("["))
    vec[29] += 0.50 * min(3, stmt.count("\u222b") + stmt.count("\u2211") + stmt.count("\u220f"))
    vec[30] += 0.50 * min(3, stmt.count("\u2264") + stmt.count("<") + stmt.count("\u2223"))
    vec[31] += 0.50 * min(3, stmt.count("\u2016") + stmt.count("\u2243") + stmt.count("\u22a5") + stmt.count("\u22a4"))
    return vec


class VerdictCacheOdessy:
    def __init__(self) -> None:
        self._store: Dict[str, Dict[str, Any]] = {}
        self.hits: int = 0
        self.misses: int = 0

    def evaluate_cached(
        self,
        informal_statement: str,
        lean_statement: str,
        *,
        printed_axioms: Sequence[str] = (),
    ) -> Dict[str, Any]:
        anon = anonymize_lean_declaration_name(lean_statement)
        ax_part = ",".join(sorted(str(a).strip() for a in printed_axioms if str(a).strip()))
        key = hashlib.sha256(f"{informal_statement.strip()}||{anon}||{ax_part}".encode("utf-8")).hexdigest()
        hit = self._store.get(key)
        if hit is not None:
            self.hits += 1
            return dict(hit, cache_hit=True)
        self.misses += 1
        res = classify_pg02_pair_identifier_blind(informal_statement, lean_statement, printed_axioms=printed_axioms)
        self._store[key] = res
        return dict(res, cache_hit=False)


_GLOBAL_VERDICT_CACHE = VerdictCacheOdessy()


def _default_benchmark_paths() -> Dict[str, Optional[pathlib.Path]]:
    here = pathlib.Path(__file__).resolve()
    candidates_repo = [
        here.parent.parent,
        here.parent,
        pathlib.Path.cwd(),
        pathlib.Path.cwd() / "github" / "proofgate",
    ]
    part1_p: Optional[pathlib.Path] = None
    part2_p: Optional[pathlib.Path] = None
    manifest_p: Optional[pathlib.Path] = None
    aday550_p: Optional[pathlib.Path] = None
    singleflight_p: Optional[pathlib.Path] = None
    for base in candidates_repo:
        p1 = base / "benchmarks" / "pg02_filo_v1_part1.jsonl"
        p2 = base / "benchmarks" / "pg02_filo_v1_part2.jsonl"
        mf = base / "benchmarks" / "pg02_filo_v23_manifest.json"
        ad = base / "benchmarks" / "pg02_filo_aday_550_statik.jsonl"
        sf = base / "benchmarks" / "PG02FiloSingleFlightBatch.lean"
        if p1.is_file() and p2.is_file():
            part1_p, part2_p = p1, p2
            if mf.is_file():
                manifest_p = mf
            if ad.is_file():
                aday550_p = ad
            if sf.is_file():
                singleflight_p = sf
            break
    hard200_p: Optional[pathlib.Path] = None
    for h_cand in [
        here.parent.parent / "benchmarks" / "proofgate_hard200_v35_canonical.jsonl",
        here.parent / "benchmarks" / "proofgate_hard200_v35_canonical.jsonl",
        here.parent.parent.parent.parent / "benchmarks" / "proofgate_hard200_v35_canonical.jsonl",
        pathlib.Path.cwd() / "benchmarks" / "proofgate_hard200_v35_canonical.jsonl",
    ]:
        if h_cand.is_file():
            hard200_p = h_cand
            break
    return {
        "part1": part1_p,
        "part2": part2_p,
        "manifest": manifest_p,
        "hard200": hard200_p,
        "aday550": aday550_p,
        "singleflight": singleflight_p,
    }


def _intra_filo_alpha_key(lean_stmt: str) -> str:
    """Python 3.10-3.12 safe universe-erased alpha-equivalence signature key (no backslashes inside f-strings)."""
    anon = anonymize_lean_declaration_name(lean_stmt)
    anon_u = re.sub(r"\bType\s+[A-Za-z0-9_']+", "Type*", re.sub(r"\.\{[^{}]*\}", "", anon))
    b_part, r_part = _split_anon_sig_colon(anon_u)
    b_norm = re.sub(
        r"\{\s*([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Type\*\s*\}",
        r"{\1 : Type*} {\2 : Type*}",
        _WS_RE.sub(" ", b_part),
    )
    env_map: Dict[str, str] = {}
    for m_bv in re.finditer(r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:", b_norm):
        vnm = m_bv.group(1)
        if vnm not in env_map:
            env_map[vnm] = f"~v{len(env_map)}"

    def _apply_env(txt: str) -> str:
        if not env_map:
            return txt
        return re.sub(r"(?<!\.)\b([A-Za-z_][A-Za-z0-9_']*)\b", lambda mo: env_map.get(mo.group(1), mo.group(1)), txt)

    b_alpha = _apply_env(b_norm)
    r_alpha = _apply_env(r_part)
    tc_toks = sorted(re.findall(r"\[[^\]]+\]", b_alpha))
    imp_toks = sorted(re.findall(r"\{[^{}]+\}", b_alpha))
    b_rem_norm = _WS_RE.sub("", re.sub(r"\[[^\]]+\]|\{[^{}]+\}", " ", b_alpha))
    r_alpha_compact = _WS_RE.sub("", r_alpha)
    imp_joined = "|".join(imp_toks)
    tc_joined = "|".join(tc_toks)
    return f"{imp_joined}||{tc_joined}||{b_rem_norm}||{r_alpha_compact}"


def verify_pg02_filo_v23_manifest(
    *,
    manifest_path: Optional[pathlib.Path] = None,
    part1_bytes: Optional[bytes] = None,
    part2_bytes: Optional[bytes] = None,
    hard200_bytes: Optional[bytes] = None,
    aday550_bytes: Optional[bytes] = None,
    singleflight_bytes: Optional[bytes] = None,
) -> Dict[str, Any]:
    """Cryptographically verify pg02_filo_v23_manifest.json SHA-256 and row/byte invariants."""
    paths = _default_benchmark_paths()
    mf_path = manifest_path or paths["manifest"]
    if mf_path is None or not mf_path.is_file():
        return {"ok": False, "errors": ["MISSING_PG02_FILO_MANIFEST"]}
    mf_raw = mf_path.read_text(encoding="utf-8")
    mf_obj = strict_json_loads_eg(mf_raw)
    errors: List[str] = []

    p1_b = part1_bytes if part1_bytes is not None else (paths["part1"].read_bytes() if paths["part1"] else b"")
    p2_b = part2_bytes if part2_bytes is not None else (paths["part2"].read_bytes() if paths["part2"] else b"")
    h2_b = hard200_bytes if hard200_bytes is not None else (paths["hard200"].read_bytes() if paths["hard200"] else None)
    ad_b = aday550_bytes if aday550_bytes is not None else (paths["aday550"].read_bytes() if paths["aday550"] else None)
    sf_b = singleflight_bytes if singleflight_bytes is not None else (paths["singleflight"].read_bytes() if paths["singleflight"] else None)

    p1_sha = hashlib.sha256(p1_b).hexdigest()
    p2_sha = hashlib.sha256(p2_b).hexdigest()
    p1_txt = p1_b.decode("utf-8")
    p2_txt = p2_b.decode("utf-8")
    concat_txt = p1_txt + ("" if p1_txt.endswith("\n") else "\n") + p2_txt
    full_sha = hashlib.sha256(concat_txt.encode("utf-8")).hexdigest()

    p1_rows = [strict_json_loads_eg(ln) for ln in p1_txt.splitlines() if ln.strip()]
    p2_rows = [strict_json_loads_eg(ln) for ln in p2_txt.splitlines() if ln.strip()]
    all_150 = p1_rows + p2_rows
    f_cnt = sum(1 for r in all_150 if str(r.get("label", "")).strip().upper() == "FAITHFUL")
    u_cnt = sum(1 for r in all_150 if str(r.get("label", "")).strip().upper() == "UNFAITHFUL")
    zs_cnt = sum(
        1
        for r in all_150
        if str(r.get("label", "")).strip().upper() == "UNFAITHFUL" and r.get("lean_provable_despite_unfaithful") is True
    )

    for field_nm in ("part1_sha256", "part2_sha256", "full_corpus_sha256"):
        val = str(mf_obj.get(field_nm) or "")
        if not _HEX64_RE.match(val):
            errors.append(f"INVALID_SHA256_FORMAT:{field_nm}")
    if mf_obj.get("part1_sha256") != p1_sha:
        errors.append("PART1_SHA256_MISMATCH")
    if mf_obj.get("part2_sha256") != p2_sha:
        errors.append("PART2_SHA256_MISMATCH")
    if mf_obj.get("full_corpus_sha256") != full_sha:
        errors.append("FULL_CORPUS_SHA256_MISMATCH")
    if mf_obj.get("part1_bytes") != len(p1_b):
        errors.append("PART1_BYTES_MISMATCH")
    if mf_obj.get("part2_bytes") != len(p2_b):
        errors.append("PART2_BYTES_MISMATCH")
    if mf_obj.get("part1_rows") != len(p1_rows) or mf_obj.get("part2_rows") != len(p2_rows):
        errors.append("PART_ROW_COUNT_MISMATCH")
    if mf_obj.get("unique_canonical_count") != len(all_150):
        errors.append("UNIQUE_CANONICAL_COUNT_MISMATCH")
    if mf_obj.get("faithful_count") != f_cnt or mf_obj.get("unfaithful_count") != u_cnt:
        errors.append("POLARITY_COUNT_MISMATCH")
    if mf_obj.get("zero_sorry_trap_count") != zs_cnt:
        errors.append("ZERO_SORRY_TRAP_COUNT_MISMATCH")
    if h2_b is not None and "companion_hard200_sha256" in mf_obj:
        if hashlib.sha256(h2_b).hexdigest() != mf_obj.get("companion_hard200_sha256"):
            errors.append("COMPANION_HARD200_SHA256_MISMATCH")
    if ad_b is not None and "aday_550_static_sha256" in mf_obj:
        if hashlib.sha256(ad_b).hexdigest() != mf_obj.get("aday_550_static_sha256"):
            errors.append("ADAY_550_STATIC_SHA256_MISMATCH")
    if sf_b is not None and "singleflight_batch90_lean_sha256" in mf_obj:
        if hashlib.sha256(sf_b).hexdigest() != mf_obj.get("singleflight_batch90_lean_sha256"):
            errors.append("SINGLEFLIGHT_BATCH90_SHA256_MISMATCH")

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "manifest_version": mf_obj.get("manifest_version"),
        "part1_sha256": p1_sha,
        "part2_sha256": p2_sha,
        "full_corpus_sha256": full_sha,
        "part1_bytes": len(p1_b),
        "part2_bytes": len(p2_b),
        "faithful_count": f_cnt,
        "unfaithful_count": u_cnt,
        "zero_sorry_trap_count": zs_cnt,
    }


def load_and_reconcile_unified_350_corpus(
    *,
    part1_text: Optional[str] = None,
    part2_text: Optional[str] = None,
    hard200_text: Optional[str] = None,
    strict_manifest_verify: bool = False,
) -> Dict[str, Any]:
    paths = _default_benchmark_paths()
    custom_texts = part1_text is not None or part2_text is not None or hard200_text is not None
    if part1_text is None and paths["part1"] is not None:
        part1_text = paths["part1"].read_text(encoding="utf-8")
    if part2_text is None and paths["part2"] is not None:
        part2_text = paths["part2"].read_text(encoding="utf-8")
    if hard200_text is None and paths["hard200"] is not None:
        hard200_text = paths["hard200"].read_text(encoding="utf-8")
    if part1_text is None or part2_text is None:
        raise FileNotFoundError("pg02_filo_v1_part1.jsonl and pg02_filo_v1_part2.jsonl are required")

    manifest_check: Optional[Dict[str, Any]] = None
    if not custom_texts and paths["manifest"] is not None:
        manifest_check = verify_pg02_filo_v23_manifest()
        if strict_manifest_verify and not manifest_check["ok"]:
            raise ValueError(f"PG-02 manifest verification failed: {manifest_check['errors']}")

    p1_rows = [strict_json_loads_eg(ln) for ln in part1_text.splitlines() if ln.strip()]
    p2_rows = [strict_json_loads_eg(ln) for ln in part2_text.splitlines() if ln.strip()]
    raw_pg02 = p1_rows + p2_rows
    if hard200_text is not None:
        hard200_rows = [strict_json_loads_eg(ln) for ln in hard200_text.splitlines() if ln.strip()]
        hard200_source = "benchmarks/proofgate_hard200_v35_canonical.jsonl"
        hard200_sha256 = hashlib.sha256(hard200_text.encode("utf-8")).hexdigest()
    else:
        hard200_rows = [r for r in raw_pg02 if set(r.get("origin_sources") or []) & HARD200_CLEAN_20_SLICES]
        hard200_source = "pg02_filo_v1_part1+2[20_clean_hard200_slices]"
        hard200_sha256 = hashlib.sha256(
            "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in hard200_rows).encode("utf-8")
        ).hexdigest()

    is_canonical_150_split = (
        len(p1_rows) == 75
        and len(p2_rows) == 75
        and all(str(r.get("example_id", "")).startswith("pg02-filo-") for r in raw_pg02)
    )
    all_hub_sources = {s for r in raw_pg02 for s in (r.get("origin_sources") or []) if str(s).startswith("hub:")}
    non_hard200_22_slices = all_hub_sources - HARD200_CLEAN_20_SLICES
    distinct_primary_sources = sorted(
        {str(r.get("primary_source")).strip() for r in raw_pg02 if r.get("primary_source")}
        | {str(s) for r in raw_pg02 for s in (r.get("origin_sources") or [])}
    )

    hard200_alpha_keys = {_intra_filo_alpha_key(str(r.get("lean_statement") or "")) for r in hard200_rows}
    quarantined_dirty: List[Dict[str, Any]] = []
    intra_filo_deduped: List[str] = []
    intra_filo_universe_alpha_flagged: List[str] = []
    cross_split_overlaps: List[str] = []
    clean_filo_150: List[Dict[str, Any]] = []
    seen_filo_alpha_keys: Set[str] = set()
    seen_canonical_shas: Set[str] = set()

    for r in raw_pg02:
        if not is_canonical_150_split:
            srcs = set(r.get("origin_sources") or [])
            if srcs:
                if not (srcs & non_hard200_22_slices) or (srcs & HARD200_CLEAN_20_SLICES):
                    continue
        ok_h, h_reasons = audit_pg02_hygiene_standalone(str(r.get("lean_statement") or ""))
        if not ok_h:
            quarantined_dirty.append({"example_id": r.get("example_id"), "reasons": h_reasons})
            continue
        c_sha = str(r.get("canonical_sha256") or hashlib.sha256(anonymize_lean_declaration_name(str(r.get("lean_statement") or "")).encode("utf-8")).hexdigest())
        akey = _intra_filo_alpha_key(str(r.get("lean_statement") or ""))
        if is_canonical_150_split:
            if c_sha in seen_canonical_shas:
                intra_filo_deduped.append(str(r.get("example_id")))
                continue
            seen_canonical_shas.add(c_sha)
            if akey in seen_filo_alpha_keys:
                intra_filo_universe_alpha_flagged.append(str(r.get("example_id")))
            seen_filo_alpha_keys.add(akey)
        else:
            if akey in seen_filo_alpha_keys:
                intra_filo_deduped.append(str(r.get("example_id")))
                continue
            seen_filo_alpha_keys.add(akey)
        if akey in hard200_alpha_keys:
            cross_split_overlaps.append(str(r.get("example_id")))
        clean_filo_150.append(r)

    concat_150_txt = part1_text + ("" if part1_text.endswith("\n") else "\n") + part2_text
    return {
        "reconcile_mode": "canonical_150_distilled" if is_canonical_150_split else "raw_550_hub_harvest",
        "part1_raw_rows": len(p1_rows),
        "part2_raw_rows": len(p2_rows),
        "part1_bytes": len(part1_text.encode("utf-8")),
        "part2_bytes": len(part2_text.encode("utf-8")),
        "part1_sha256": hashlib.sha256(part1_text.encode("utf-8")).hexdigest(),
        "part2_sha256": hashlib.sha256(part2_text.encode("utf-8")).hexdigest(),
        "full_filo_150_sha256": hashlib.sha256(concat_150_txt.encode("utf-8")).hexdigest(),
        "hard200_source": hard200_source,
        "companion_hard200_manifest_sha256": hard200_sha256,
        "distinct_filo_provenance_sources": len(distinct_primary_sources),
        "quarantined_syntax_rows": len(quarantined_dirty),
        "intra_filo_alpha_duplicates_removed": intra_filo_deduped,
        "intra_filo_universe_alpha_overlaps_flagged": intra_filo_universe_alpha_flagged,
        "cross_split_alpha_overlaps_flagged": cross_split_overlaps,
        "manifest_verified": bool(manifest_check["ok"]) if manifest_check is not None else None,
        "manifest_errors": list(manifest_check["errors"]) if manifest_check is not None else [],
        "hard200_rows": hard200_rows,
        "pg02_filo_150_rows": clean_filo_150,
    }


def evaluate_unified_pg02_350_corpus(
    *,
    records_override: Optional[Sequence[Mapping[str, Any]]] = None,
    part1_text: Optional[str] = None,
    part2_text: Optional[str] = None,
    hard200_text: Optional[str] = None,
    strict_manifest_verify: bool = False,
) -> Dict[str, Any]:
    cache = VerdictCacheOdessy()
    if records_override is not None:
        reconcile_meta: Dict[str, Any] = {"mode": "custom_records_override"}
        tagged_rows = [("custom", dict(r)) for r in records_override]
    else:
        rec = load_and_reconcile_unified_350_corpus(
            part1_text=part1_text,
            part2_text=part2_text,
            hard200_text=hard200_text,
            strict_manifest_verify=strict_manifest_verify,
        )
        reconcile_meta = {k: v for k, v in rec.items() if k not in ("hard200_rows", "pg02_filo_150_rows")}
        tagged_rows = [("pg02_filo_150", r) for r in rec["pg02_filo_150_rows"]] + [
            ("hard200_v35", r) for r in rec["hard200_rows"]
        ]
    t0 = time.perf_counter()
    tp = tn = fp = fn = 0
    split_stats: Dict[str, Dict[str, int]] = {
        "pg02_filo_150": {"total": 0, "tp": 0, "tn": 0, "fp": 0, "fn": 0},
        "hard200_v35": {"total": 0, "tp": 0, "tn": 0, "fp": 0, "fn": 0},
        "custom": {"total": 0, "tp": 0, "tn": 0, "fp": 0, "fn": 0},
    }
    zero_sorry_total = zero_sorry_caught = 0
    zero_sorry_filo = zero_sorry_hard200 = 0
    reason_hist: Counter[str] = Counter()
    merkle_leaves: List[bytes] = []
    embeddings: List[List[float]] = []
    qualities: List[float] = []
    mismatches: List[Dict[str, Any]] = []
    for split_name, row in tagged_rows:
        ex_id = str(row.get("example_id") or "unknown")
        gold = str(row.get("label") or "FAITHFUL").strip().upper()
        res = cache.evaluate_cached(
            str(row.get("informal_statement") or ""),
            str(row.get("lean_statement") or ""),
        )
        pred = res["predicted_label"]
        for r_code in res["reasons"]:
            reason_hist[r_code] += 1
        st = split_stats.setdefault(split_name, {"total": 0, "tp": 0, "tn": 0, "fp": 0, "fn": 0})
        st["total"] += 1
        correct = pred == gold
        if gold == "UNFAITHFUL":
            if row.get("lean_provable_despite_unfaithful") is True:
                zero_sorry_total += 1
                if split_name == "pg02_filo_150":
                    zero_sorry_filo += 1
                elif split_name == "hard200_v35":
                    zero_sorry_hard200 += 1
                if pred == "UNFAITHFUL":
                    zero_sorry_caught += 1
            if pred == "UNFAITHFUL":
                tp += 1
                st["tp"] += 1
            else:
                fn += 1
                st["fn"] += 1
                mismatches.append({"example_id": ex_id, "split": split_name, "gold": gold, "pred": pred})
        else:
            if pred == "FAITHFUL":
                tn += 1
                st["tn"] += 1
            else:
                fp += 1
                st["fp"] += 1
                mismatches.append(
                    {"example_id": ex_id, "split": split_name, "gold": gold, "pred": pred, "reasons": res["reasons"]}
                )
        merkle_leaves.append(
            canonical_json_bytes_v230(
                {
                    "example_id": ex_id,
                    "split": split_name,
                    "predicted_label": pred,
                    "anonymized_sha256": res["anonymized_sha256"],
                }
            )
        )
        embeddings.append(_embed_theorem_for_vas(row))
        qualities.append(1.0 if correct else 0.5)
    cold_ms = max(0.001, (time.perf_counter() - t0) * 1000.0)
    t1 = time.perf_counter()
    for _, row in tagged_rows:
        cache.evaluate_cached(
            str(row.get("informal_statement") or ""),
            str(row.get("lean_statement") or ""),
        )
    warm_ms = max(0.001, (time.perf_counter() - t1) * 1000.0)
    total_n = len(tagged_rows)
    vas_stats = (
        compute_vas_q_spectral_perturbation_stdlib(embeddings, qualities=qualities)
        if embeddings
        else {
            "vs_05": 0.0,
            "vs_1": 0.0,
            "vs_2": 0.0,
            "vs_inf": 0.0,
            "vs_q": 0.0,
            "qvs": 0.0,
            "selected_q": 1.0,
            "vas_min": 0.0,
            "vas_max": 0.0,
        }
    )
    vas_summary = {k: v for k, v in vas_stats.items() if k != "vas_scores"}
    precision = tp / float(tp + fp) if (tp + fp) > 0 else 1.0
    recall = tp / float(tp + fn) if (tp + fn) > 0 else 1.0
    fpr = fp / float(fp + tn) if (fp + tn) > 0 else 0.0
    f1 = (2.0 * precision * recall / (precision + recall)) if (precision + recall) > 0 else 0.0
    accuracy = (tp + tn) / float(max(1, total_n))
    r1 = min(100, int(round(100.0 * (1.0 - fpr))))
    r2 = min(100, int(round(100.0 * recall)))
    r3 = min(100, int(round(100.0 * f1)))
    r4 = 100 if float(vas_summary.get("vs_2", 0.0)) >= 3.0 else 65
    manifest_ok = reconcile_meta.get("manifest_verified")
    r5 = 55 if manifest_ok is False else 100
    gate_bps = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(r1, r2, r3, r4, r5)
    passed = (fp == 0) and (recall >= 0.95) and (gate_bps >= 4200) and (manifest_ok is not False)
    if records_override is None and total_n != 350:
        passed = False
    op_portfolio = evaluate_konu4_creativedc_iai_pg02_portfolio()
    report: Dict[str, Any] = {
        "schema": "proofgate.eg_frontier_pg02.v2_3_1",
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "PG02_UNIFIED_350_PASS" if passed else "PG02_UNIFIED_350_REGRESSION_FAIL",
        "module_version": MODULE_VERSION,
        "closed_deadend": CLOSED_DEADEND_V231,
        "cost_usd": COST_USD,
        "kural3_zero_chr36": True,
        "identifier_blind_enforced": True,
        "total_theorems": total_n,
        "faithful_total": tn + fp,
        "unfaithful_total": tp + fn,
        "confusion_matrix": {"tp": tp, "tn": tn, "fp": fp, "fn": fn},
        "accuracy_pct": round(100.0 * accuracy, 4),
        "precision_pct": round(100.0 * precision, 4),
        "recall_pct": round(100.0 * recall, 4),
        "fpr_pct": round(100.0 * fpr, 4),
        "f1": round(f1, 6),
        "zero_sorry_traps_verified_hard200": zero_sorry_hard200,
        "zero_sorry_traps_verified_pg02_filo": zero_sorry_filo,
        "zero_sorry_traps_total": zero_sorry_total,
        "zero_sorry_traps_caught": zero_sorry_caught,
        "zero_sorry_trap_recall_pct": round(100.0 * zero_sorry_caught / float(max(1, zero_sorry_total)), 4),
        "split_breakdown": {k: v for k, v in split_stats.items() if v["total"] > 0},
        "reconciliation": reconcile_meta,
        "vendi_and_vas_q": vas_summary,
        "creativedc_iai_8op_portfolio": op_portfolio,
        "odessy_verdict_cache": {
            "cold_eval_ms": round(cold_ms, 3),
            "warm_cache_ms": round(warm_ms, 3),
            "speedup_x": round(cold_ms / warm_ms, 2),
            "cache_hits": cache.hits,
            "cache_misses": cache.misses,
        },
        "konu4_5ring_scores": [r1, r2, r3, r4, r5],
        "gate_score_bps": gate_bps,
        "rfc6962_merkle_root_sha256": compute_rfc6962_merkle_root_hex(merkle_leaves),
        "top_discrepancy_codes": dict(reason_hist.most_common(15)),
        "mismatches": mismatches[:10],
        "violations": [] if passed else ["PG02_UNIFIED_350_REGRESSION_FAIL"],
    }
    assert_kural3_zero_chr36(json.dumps(report, ensure_ascii=False))
    return report


def export_pg02_v230_sarif(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = "benchmarks/pg02_unified_350_v230_regression_report.json",
) -> Dict[str, Any]:
    safe_uri = normalize_eg_sarif_uri(artifact_uri)
    results: List[Dict[str, Any]] = []
    for idx, v_code in enumerate(list(report.get("violations") or []), start=1):
        rid = str(v_code)
        msg = f"ProofGate v{MODULE_VERSION} EG-Frontier PG-02 violation: {rid}"
        fp_hex = hashlib.sha256(f"{rid}|{safe_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append(
            {
                "ruleId": rid,
                "level": "error",
                "message": {"text": msg},
                "partialFingerprints": {"primaryLocationLineHash": fp_hex},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri, "uriBaseId": "SRCROOT"},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "kural3ZeroChr36": True,
            "costUsd": COST_USD,
            "gateScoreBps": report.get("gate_score_bps", 0),
            "rfc6962MerkleRootSha256": report.get("rfc6962_merkle_root_sha256", ""),
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-EGFrontier-PG02-v231",
                        "semanticVersion": MODULE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc
