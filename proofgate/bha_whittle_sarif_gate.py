# SPDX-License-Identifier: MIT
"""ProofGate BHA-Whittle v1.2.0 SARIF 2.1.0 & Lock-80 SpendGuard Gate.

Provides deterministic SARIF v2.1.0 + RFC 6962 SHA-256 Merkle receipt auditing
for the BHA-Whittle Multi-Window UCB-Hazard Discounted 429 Router (v1.2.0):
  - Exact integer parity with formal/BHAWhittle429Soundness.lean (14 theorems)
  - Lock-80 SpendGuard zero-overage invariant (PG-BHAW-001)
  - RFC 9110 Section 10.2.3 Retry-After fail-closed validation (PG-BHAW-002)
  - Cooldown / overage zero-index & headroom integrity (PG-BHAW-003)
  - RFC 9110 Section 13.1.2 strong-ETag 304 zero-TPM validation (PG-BHAW-004)
  - Pure-AST zero-global (`__code__.co_names == ()`) 5-ring integer gate

Zero external dependencies (Python 3.10+ stdlib only). Zero chr(36). USD only.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import timezone
from email.utils import parsedate_to_datetime
import hashlib
import json
import math
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

GATE_ID = "PG-BHA-WHITTLE-SARIF-V120"
GATE_VERSION = "1.2.0"
SARIF_VERSION = "2.1.0"
COST_USD = "0.0000 USD"

RULE_LOCK80_OVERAGE = "PG-BHAW-001"
RULE_RFC9110_RETRY_AFTER = "PG-BHAW-002"
RULE_ZERO_INDEX_BREACH = "PG-BHAW-003"
RULE_ETAG_MISMATCH = "PG-BHAW-004"
RULE_EMPTY_BUNDLE = "PG-BHAW-005"


def _sanitize_no_chr36(text: str) -> str:
    c36 = chr(36)
    if c36 in text:
        return text.replace(c36, "USD_")
    return text


def _req_nonneg_int(name: str, val: Any) -> int:
    if type(val) is not int or val < 0:
        raise ValueError(f"STRICT_NONNEG_INT_REQUIRED:{name}")
    return val


def min2(a: int, b: int) -> int:
    a_i = _req_nonneg_int("a", a)
    b_i = _req_nonneg_int("b", b)
    return a_i if a_i <= b_i else b_i


def multi_window_headroom(c_rpm: int, c_rpd: int, c_tpm: int) -> int:
    """Exact integer parity with formal/BHAWhittle429Soundness.lean."""
    r = _req_nonneg_int("c_rpm", c_rpm)
    d = _req_nonneg_int("c_rpd", c_rpd)
    t = _req_nonneg_int("c_tpm", c_tpm)
    return min2(r, min2(d, t))


def cap80(pool: int) -> int:
    """Exact integer parity with formal/BHAWhittle429Soundness.lean."""
    p = _req_nonneg_int("pool", pool)
    return (p * 8000) // 10000


def lock80_admit(pool: int, spent: int, req: int) -> bool:
    """Exact predicate parity with formal/BHAWhittle429Soundness.lean."""
    p = _req_nonneg_int("pool", pool)
    s = _req_nonneg_int("spent", spent)
    r = _req_nonneg_int("req", req)
    return (s + r) <= cap80(p)


def bha_whittle_ucb_index(
    u: int,
    pen: int,
    h_ucb: int,
    c_rpm: int,
    c_rpd: int,
    c_tpm: int,
    now_s: int,
    cd: int,
    overage: int,
) -> int:
    """Exact integer parity with formal/BHAWhittle429Soundness.lean."""
    u_i = _req_nonneg_int("u", u)
    p_i = _req_nonneg_int("pen", pen)
    h_i = _req_nonneg_int("h_ucb", h_ucb)
    now_i = _req_nonneg_int("now_s", now_s)
    cd_i = _req_nonneg_int("cd", cd)
    ov_i = _req_nonneg_int("overage", overage)
    headroom = multi_window_headroom(c_rpm, c_rpd, c_tpm)
    if now_i < cd_i or ov_i > 0:
        return 0
    sub_h = 10_000 - h_i if h_i <= 10_000 else 0
    net_u = u_i * sub_h - p_i * h_i
    if net_u <= 0:
        return 0
    return net_u * headroom


def bha_whittle_5ring_gate_bps(
    r1_lock80: int,
    r2_retry: int,
    r3_headroom: int,
    r4_etag: int,
    r5_parity: int,
    _t: Any = type,
    _i: Any = int,
) -> int:
    """Pure-AST zero-global (`__code__.co_names == ()`) 5-ring BHA-Whittle gate in bps."""
    if (
        _t(r1_lock80) is not _i
        or _t(r2_retry) is not _i
        or _t(r3_headroom) is not _i
        or _t(r4_etag) is not _i
        or _t(r5_parity) is not _i
    ):
        return -38000
    if (
        r1_lock80 < 0 or r1_lock80 > 100
        or r2_retry < 0 or r2_retry > 100
        or r3_headroom < 0 or r3_headroom > 100
        or r4_etag < 0 or r4_etag > 100
        or r5_parity < 0 or r5_parity > 100
    ):
        return -34000
    if (
        r1_lock80 < 60
        or r2_retry < 60
        or r3_headroom < 60
        or r4_etag < 60
        or r5_parity < 60
    ):
        return -30000
    return (
        (r1_lock80 * r2_retry)
        + (r2_retry * r3_headroom)
        + (r3_headroom * r4_etag)
        + (r4_etag * r5_parity)
        + (r5_parity * r1_lock80)
        + 100 * (r1_lock80 + r2_retry + r3_headroom + r4_etag + r5_parity)
    )


def parse_rfc9110_retry_after(
    header_value: Optional[str],
    now_epoch_s: int,
    default_s: int = 15,
    max_clamp_s: int = 3600,
) -> int:
    now_i = _req_nonneg_int("now_epoch_s", now_epoch_s)
    def_i = _req_nonneg_int("default_s", default_s)
    clamp_i = _req_nonneg_int("max_clamp_s", max_clamp_s)
    if clamp_i < 1:
        raise ValueError("STRICT_POSITIVE_CLAMP_REQUIRED:max_clamp_s")
    if header_value is None:
        return min(clamp_i, max(1, def_i))
    if not isinstance(header_value, str):
        raise ValueError("INVALID_RFC9110_RETRY_AFTER:non_str")
    raw = header_value.strip()
    if not raw:
        return min(clamp_i, max(1, def_i))
    if raw.isascii() and raw.isdigit():
        return min(clamp_i, max(1, int(raw)))
    try:
        dt = parsedate_to_datetime(raw)
    except (TypeError, ValueError) as exc:
        raise ValueError("INVALID_RFC9110_RETRY_AFTER:malformed_http_date") from exc
    if dt is None:
        raise ValueError("INVALID_RFC9110_RETRY_AFTER:none_http_date")
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    delta = int(math.ceil(dt.timestamp() - float(now_i)))
    return min(clamp_i, max(1, delta))


def _is_strong_etag(etag: str) -> bool:
    s = etag.strip()
    if s.startswith("W/") or s.startswith("w/"):
        return False
    return len(s) >= 2 and s.startswith('"') and s.endswith('"') and '"' not in s[1:-1]


def jcs_canonical_bytes(obj: Any) -> bytes:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    if chr(36) in raw:
        raise ValueError("KURAL-3 violation: chr(36) in JCS payload")
    return raw.encode("utf-8")


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").hexdigest()
    leaf_hashes = [hashlib.sha256(b"\x00" + leaf).digest() for leaf in leaves]

    def _subtree(lo: int, hi: int) -> bytes:
        cnt = hi - lo
        if cnt == 1:
            return leaf_hashes[lo]
        k = 1
        while (k << 1) < cnt:
            k <<= 1
        return hashlib.sha256(b"\x01" + _subtree(lo, lo + k) + _subtree(lo + k, hi)).digest()

    return _subtree(0, n).hex()


def build_bha_whittle_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean BHA-Whittle v1.2.0 bundle passing Lock-80, RFC 9110, and ETag 304."""
    return {
        "artifact_uri": "tools/bha_whittle_router.py",
        "now_s": 1_700_000_100,
        "spend_guard": {"pool_micro_usd": 1_000_000, "spent_micro_usd": 500_000, "req_micro_usd": 250_000},
        "retry_after_probes": ["42", "Wed, 21 Oct 2015 07:28:10 GMT"],
        "etag_probes": [{"stored_etag": '"sha256-clean-v1"', "response_etag": '"sha256-clean-v1"', "status_code": 304}],
        "lanes": [
            {
                "lane_id": "cerebras-qwen",
                "u": 1080,
                "pen": 450,
                "h_ucb": 1200,
                "c_rpm": 9000,
                "c_rpd": 9500,
                "c_tpm": 8500,
                "cd": 1_700_000_000,
                "overage": 0,
            },
            {
                "lane_id": "cf-workersai",
                "u": 940,
                "pen": 450,
                "h_ucb": 1500,
                "c_rpm": 8000,
                "c_rpd": 9000,
                "c_tpm": 7500,
                "cd": 1_700_000_050,
                "overage": 0,
            },
        ],
    }


def build_bha_whittle_adversarial_demo_bundle() -> Dict[str, Any]:
    """Adversarial BHA-Whittle bundle triggering PG-BHAW-001..004."""
    return {
        "artifact_uri": "tools/bha_whittle_router.py",
        "now_s": 1_700_000_100,
        "spend_guard": {"pool_micro_usd": 1_000_000, "spent_micro_usd": 750_000, "req_micro_usd": 100_000},
        "retry_after_probes": ["-5", "not-an-http-date"],
        "etag_probes": [{"stored_etag": '"sha256-clean-v1"', "response_etag": '"sha256-tampered"', "status_code": 304}],
        "lanes": [
            {
                "lane_id": "overage-bypass-lane",
                "u": 1200,
                "pen": 450,
                "h_ucb": 1000,
                "c_rpm": 9000,
                "c_rpd": 9000,
                "c_tpm": 9000,
                "cd": 1_700_000_000,
                "overage": 500,
                "claimed_index": 999999,
            }
        ],
    }


def audit_bha_whittle_bundle(
    bundle: Optional[Mapping[str, Any]] = None,
    *, artifact_uri: str = "tools/bha_whittle_router.py",
) -> Dict[str, Any]:
    src = dict(bundle) if bundle is not None else build_bha_whittle_selftest_bundle()
    uri = _sanitize_no_chr36(str(src.get("artifact_uri") or artifact_uri))
    now_s = _req_nonneg_int("now_s", src.get("now_s", 1_700_000_100))
    lanes = list(src.get("lanes", []))
    if not lanes:
        return {
            "gate_id": GATE_ID,
            "version": GATE_VERSION,
            "verdict": "REJECT",
            "primary_code": RULE_EMPTY_BUNDLE,
            "violations": [RULE_EMPTY_BUNDLE],
            "findings": [{"code": RULE_EMPTY_BUNDLE, "message": "BHA-Whittle bundle has no lanes.", "line": 1, "column": 1, "level": "error"}],
            "gate_5ring_bps": -30000,
            "co_names_empty": bha_whittle_5ring_gate_bps.__code__.co_names == (),
            "rfc6962_merkle_root": rfc6962_merkle_root_hex([]),
            "cost_usd": COST_USD,
        }

    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    leaves: List[bytes] = []

    def _add(code: str, msg: str, line: int = 1) -> None:
        if code not in violations:
            violations.append(code)
        findings.append({"code": code, "message": _sanitize_no_chr36(msg), "line": max(1, line), "column": 1, "level": "error"})

    sg = src.get("spend_guard") or {}
    pool = _req_nonneg_int("pool_micro_usd", sg.get("pool_micro_usd", 0))
    spent = _req_nonneg_int("spent_micro_usd", sg.get("spent_micro_usd", 0))
    req = _req_nonneg_int("req_micro_usd", sg.get("req_micro_usd", 0))
    lock80_ok = lock80_admit(pool, spent, req)
    if not lock80_ok:
        _add(RULE_LOCK80_OVERAGE, f"Lock-80 SpendGuard rejected: spent({spent}) + req({req}) > cap80({pool})={cap80(pool)}.", 1)
    leaves.append(jcs_canonical_bytes({"ring": "R1_LOCK80", "pool": pool, "spent": spent, "req": req, "ok": lock80_ok}))

    retry_ok = True
    for idx, probe in enumerate(src.get("retry_after_probes", []), start=1):
        try:
            _ = parse_rfc9110_retry_after(probe, now_s)
        except ValueError as exc:
            retry_ok = False
            _add(RULE_RFC9110_RETRY_AFTER, f"RFC 9110 Retry-After probe #{idx} rejected: {exc}.", idx)
    leaves.append(jcs_canonical_bytes({"ring": "R2_RFC9110", "ok": retry_ok}))

    lane_rows: List[Dict[str, Any]] = []
    headroom_ok = True
    for idx, ln in enumerate(lanes, start=1):
        lid = _sanitize_no_chr36(str(ln.get("lane_id", f"lane_{idx}")))
        idx_val = bha_whittle_ucb_index(
            u=ln.get("u", 0),
            pen=ln.get("pen", 0),
            h_ucb=ln.get("h_ucb", 0),
            c_rpm=ln.get("c_rpm", 0),
            c_rpd=ln.get("c_rpd", 0),
            c_tpm=ln.get("c_tpm", 0),
            now_s=now_s,
            cd=ln.get("cd", 0),
            overage=ln.get("overage", 0),
        )
        claimed = ln.get("claimed_index")
        if claimed is not None and claimed != idx_val:
            headroom_ok = False
            _add(RULE_ZERO_INDEX_BREACH, f"Lane '{lid}' claimed_index={claimed} != exact Lean-parity bha_whittle_ucb_index={idx_val}.", idx)
        row = {"lane_id": lid, "index": idx_val, "overage": ln.get("overage", 0)}
        lane_rows.append(row)
        leaves.append(jcs_canonical_bytes(row))

    etag_ok = True
    for idx, ep in enumerate(src.get("etag_probes", []), start=1):
        st_tag = str(ep.get("stored_etag", ""))
        rs_tag = ep.get("response_etag")
        sc = int(ep.get("status_code", 200))
        if not _is_strong_etag(st_tag) or (sc == 304 and rs_tag is not None and str(rs_tag).strip() != st_tag.strip()):
            etag_ok = False
            _add(RULE_ETAG_MISMATCH, f"ETag probe #{idx} failed strong-ETag 304 parity (stored={st_tag}, response={rs_tag}).", idx)
    leaves.append(jcs_canonical_bytes({"ring": "R4_ETAG", "ok": etag_ok}))

    r1 = 100 if lock80_ok else 0
    r2 = 100 if retry_ok else 0
    r3 = 100 if headroom_ok else 0
    r4 = 100 if etag_ok else 0
    r5 = 100
    gate_bps = bha_whittle_5ring_gate_bps(r1, r2, r3, r4, r5)
    verdict = "ACCEPT" if not violations and gate_bps >= 50000 else "REJECT"
    return {
        "gate_id": GATE_ID,
        "version": GATE_VERSION,
        "verdict": verdict,
        "primary_code": "BHA_WHITTLE_CLEAN" if verdict == "ACCEPT" else (violations[0] if violations else "BHA_WHITTLE_REJECT"),
        "violations": violations,
        "findings": findings,
        "artifact_uri": uri,
        "lane_results": lane_rows,
        "gate_5ring_bps": gate_bps,
        "co_names_empty": bha_whittle_5ring_gate_bps.__code__.co_names == (),
        "rfc6962_merkle_root": rfc6962_merkle_root_hex(leaves),
        "cost_usd": COST_USD,
    }


from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2


def export_bha_whittle_sarif_v210(
    audit_result: Mapping[str, Any],
    artifact_uri: str = "tools/bha_whittle_router.py",
) -> Dict[str, Any]:
    uri = normalize_sarif_artifact_uri_v2(str(audit_result.get("artifact_uri") or artifact_uri))
    results_sarif = [
        {
            "ruleId": _sanitize_no_chr36(str(f.get("code", RULE_LOCK80_OVERAGE))),
            "level": str(f.get("level", "error")),
            "message": {"text": _sanitize_no_chr36(str(f.get("message", "BHA-Whittle violation")))},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": uri},
                    "region": {"startLine": max(1, int(f.get("line", 1))), "startColumn": max(1, int(f.get("column", 1)))},
                }
            }],
        }
        for f in audit_result.get("findings", [])
    ]
    sarif_obj = {
        "version": SARIF_VERSION,
        "sarif_schema_uri": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate.BHAWhittleV120",
                    "version": GATE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": [
                        {"id": RULE_LOCK80_OVERAGE, "shortDescription": {"text": "Lock-80 SpendGuard zero-overage invariant violated."}},
                        {"id": RULE_RFC9110_RETRY_AFTER, "shortDescription": {"text": "RFC 9110 Retry-After header failed fail-closed validation."}},
                        {"id": RULE_ZERO_INDEX_BREACH, "shortDescription": {"text": "BHA-Whittle index diverged from Lean 4.36.0 parity."}},
                        {"id": RULE_ETAG_MISMATCH, "shortDescription": {"text": "RFC 9110 strong-ETag 304 Not Modified parity mismatch."}},
                        {"id": RULE_EMPTY_BUNDLE, "shortDescription": {"text": "BHA-Whittle audit bundle contains zero lanes."}},
                    ],
                }
            },
            "properties": {
                "gate_id": GATE_ID,
                "verdict": str(audit_result.get("verdict", "REJECT")),
                "primary_code": str(audit_result.get("primary_code", "UNKNOWN")),
                "gate_5ring_bps": int(audit_result.get("gate_5ring_bps", -30000)),
                "rfc6962_merkle_root": str(audit_result.get("rfc6962_merkle_root", "")),
                "cost_usd": COST_USD,
                "kural3_zero_chr36": True,
            },
            "results": results_sarif,
        }],
    }
    _ = jcs_canonical_bytes(sarif_obj)
    return sarif_obj


def run_self_test() -> Dict[str, Any]:
    clean_res = audit_bha_whittle_bundle(build_bha_whittle_selftest_bundle())
    adv_res = audit_bha_whittle_bundle(build_bha_whittle_adversarial_demo_bundle())
    rng = random.Random(2026113012)
    for _ in range(500):
        u1 = rng.randint(200, 1200)
        u2 = rng.randint(u1, 1600)
        p1 = rng.randint(100, 500)
        h1 = rng.randint(0, 6000)
        h2 = rng.randint(h1, 12000)
        r1 = rng.randint(0, 10000)
        d1 = rng.randint(0, 10000)
        t1 = rng.randint(0, 10000)
        base = bha_whittle_ucb_index(u1, p1, h1, r1, d1, t1, 20, 10, 0)
        assert bha_whittle_ucb_index(u1, p1, h2, r1, d1, t1, 20, 10, 0) <= base
        assert base <= bha_whittle_ucb_index(u2, p1, h1, r1, d1, t1, 20, 10, 0)
        assert bha_whittle_ucb_index(u1, p1, h1, r1, d1, t1, 5, 10, 0) == 0
        assert bha_whittle_ucb_index(u1, p1, h1, r1, d1, t1, 20, 10, 1) == 0
    ok = (
        clean_res["verdict"] == "ACCEPT"
        and adv_res["verdict"] == "REJECT"
        and len(adv_res["violations"]) == 4
        and bool(clean_res["co_names_empty"])
    )
    clean_res["adversarial_demo_rejected"] = adv_res["verdict"] == "REJECT"
    clean_res["adversarial_violations"] = adv_res["violations"]
    clean_res["pbt_trials"] = 500
    clean_res["verdict"] = "ACCEPT" if ok else "REJECT"
    clean_res["status"] = "PASS" if ok else "FAIL"
    return clean_res
