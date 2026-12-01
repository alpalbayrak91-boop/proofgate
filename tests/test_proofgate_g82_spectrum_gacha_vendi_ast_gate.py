# SPDX-License-Identifier: MIT
"""Verification test suite for ProofGate G82 (SPECTRUM + Gacha + VS_2/VAS_2 + /audit/g82 router)."""
from __future__ import annotations

import asyncio
import json
import pathlib
import random
from fractions import Fraction
from typing import Any, Dict, List

from vitrin.proofgate_g82_spectrum_gacha_vendi_ast_gate import (
    CandidateSample,
    audit_spectrum_gacha_pool,
    build_sarif_v210,
    build_similarity_gram,
    extract_ast_fingerprint,
    gacha_mode_schedule,
    run_g82_benchmark,
    true_loo_vas2,
    vendi_score_ord2,
    vendi_score_ord2_exact,
    verify_gram_psd,
)
from vitrin.proofgate_live_g82_spectrum_gacha_router import (
    G82_SARIF_RULES,
    MAX_HTTP_BODY_BYTES_G82,
    ProofGateG82ASGIApp,
    handle_audit_g82_request,
)


def test_01_sybil_clone_collapse_to_vs2_one() -> None:
    sybils = [
        CandidateSample(
            f"s{i}",
            f"def f{i}(arr{i}):\n  'doc{i}'\n  pass\n  if False:\n    x = {i}\n  tot = 0\n  for item in arr{i}:\n    tot += item\n  return tot\n",
        )
        for i in range(6)
    ]
    fps = [extract_ast_fingerprint(s.source) for s in sybils]
    assert len({fp.canonical_hash for fp in fps}) == 1
    gram = build_similarity_gram(fps, check_psd=True)
    vs2 = vendi_score_ord2(gram)
    assert abs(vs2 - 1.0) < 1e-12


def test_02_diverse_6_modes_clear_vendi_target() -> None:
    bench = run_g82_benchmark()
    arm_a = bench["arm_a_spectrum_gacha"]
    assert arm_a["verdict"] == "PASS"
    assert arm_a["roundt_unique_asts"] == 6
    assert arm_a["ast_richness_retention_bps"] == 10000
    assert arm_a["roundt_vs2"] >= 3.0
    assert arm_a["sybil_clone_count"] == 0
    assert arm_a["gram_is_psd"] is True
    assert len(arm_a["covered_modes"]) >= 6


def test_03_vanilla_sd_collapse_rejected_despite_100pct_pass() -> None:
    bench = run_g82_benchmark()
    arm_b = bench["arm_b_vanilla_sd_collapse"]
    assert arm_b["roundt_correct_count"] == 6
    assert arm_b["roundt_unique_asts"] == 2
    assert arm_b["ast_richness_retention_bps"] == 3333
    assert arm_b["verdict"] == "REJECT"
    rule_ids = {f["rule_id"] for f in arm_b["findings"]}
    assert "PG-G82-SPECTRUM-COLLAPSE" in rule_ids
    assert "PG-G82-SYBIL-CLONE" in rule_ids


def test_04_sybil_attack_arm_rejected() -> None:
    bench = run_g82_benchmark()
    arm_c = bench["arm_c_sybil_attack"]
    assert arm_c["verdict"] == "REJECT"
    assert arm_c["roundt_unique_asts"] == 1
    assert abs(arm_c["roundt_vs2"] - 1.0) < 1e-12
    rule_ids = {f["rule_id"] for f in arm_c["findings"]}
    assert {"PG-G82-SPECTRUM-COLLAPSE", "PG-G82-LOW-VENDI", "PG-G82-SYBIL-CLONE"} <= rule_ids


def test_05_true_loo_vas2_separates_unique_mode_from_clones() -> None:
    samples = [
        CandidateSample("clone_a", "def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n"),
        CandidateSample("clone_b", "def g(ys):\n  t = 0\n  for y in ys:\n    t += y\n  return t\n"),
        CandidateSample("clone_c", "def h(zs):\n  u = 0\n  for z in zs:\n    u += z\n  return u\n"),
        CandidateSample("unique_rec", "def r(xs):\n  if not xs:\n    return 0\n  return xs[0] + r(xs[1:])\n"),
    ]
    fps = [extract_ast_fingerprint(s.source) for s in samples]
    vas = true_loo_vas2(build_similarity_gram(fps, check_psd=True))
    assert vas[3] > 0.30
    assert vas[3] > vas[0]
    assert vas[3] > vas[1]
    assert vas[3] > vas[2]


def test_06_vendi_ord2_scale_invariance() -> None:
    gram = [
        [1.0, 0.25, 0.10],
        [0.25, 1.0, 0.30],
        [0.10, 0.30, 1.0],
    ]
    base = vendi_score_ord2(gram)
    for scale in (0.25, 2.0, 7.5, 100.0):
        scaled = [[c * scale for c in row] for row in gram]
        assert abs(vendi_score_ord2(scaled) - base) < 1e-12


def test_07_zero_vector_stub_anti_inflation_guard() -> None:
    stubs = [
        CandidateSample("st1", "def f(x):\n  pass\n"),
        CandidateSample("st2", "def g(y):\n  'just a doc'\n"),
        CandidateSample("st3", "def h(z):\n  if False:\n    return 1\n"),
    ]
    fps = [extract_ast_fingerprint(s.source) for s in stubs]
    assert all(fp.is_stub_or_empty for fp in fps)
    vs2 = vendi_score_ord2(build_similarity_gram(fps, check_psd=True))
    assert abs(vs2 - 1.0) < 1e-12


def test_08_gacha_mode_schedule_deterministic_and_balanced() -> None:
    s1 = gacha_mode_schedule(seed=20261129, count=8)
    s2 = gacha_mode_schedule(seed=20261129, count=8)
    assert s1 == s2
    assert len(set(s1)) == 8


def test_09_exact_rational_pbt_200_gram_matrices() -> None:
    rng = random.Random(42)
    for _ in range(200):
        n = rng.randint(2, 6)
        d = 5
        vecs = [[rng.randint(0, 3) for _ in range(d)] for _ in range(n)]
        for v in vecs:
            if sum(v) == 0:
                v[0] = 1
        gram_int = [
            [sum(vecs[i][k] * vecs[j][k] for k in range(d)) for j in range(n)]
            for i in range(n)
        ]
        vs2_q = vendi_score_ord2_exact(gram_int)
        assert Fraction(1, 1) <= vs2_q <= Fraction(n, 1)
        scaled = [[3 * val for val in row] for row in gram_int]
        assert vendi_score_ord2_exact(scaled) == vs2_q


def test_10_sarif_v210_and_zero_chr36_hygiene() -> None:
    r0 = [
        CandidateSample("a", "def f(xs):\n  return sum([x for x in xs])\n"),
        CandidateSample("b", "def g(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n"),
    ]
    rt = [r0[0], CandidateSample("a_dup", "def h(ys):\n  return sum([y for y in ys])\n")]
    report = audit_spectrum_gacha_pool(r0, rt)
    sarif = build_sarif_v210(report)
    assert sarif["version"] == "2.1.0"
    assert len(sarif["runs"][0]["results"]) >= 2

    for rel in (
        "vitrin/proofgate_g82_spectrum_gacha_vendi_ast_gate.py",
        "vitrin/proofgate_live_g82_spectrum_gacha_router.py",
    ):
        mod_path = pathlib.Path(rel)
        if mod_path.exists():
            assert chr(36) not in mod_path.read_text(encoding="utf-8")


def test_11_alpha_normalizer_strips_try_finally_and_annassign_dead_padding() -> None:
    base = (
        "def f(xs):\n"
        "  tot = 0\n"
        "  for x in xs:\n"
        "    if x % 2 == 0:\n"
        "      tot += x * x\n"
        "  return tot\n"
    )
    padded_try_finally = (
        "def g(arr):\n"
        "  try:\n"
        "    s = 0\n"
        "    for v in arr:\n"
        "      try:\n"
        "        if v % 2 == 0:\n"
        "          s += v * v\n"
        "      finally:\n"
        "        pass\n"
        "    return s\n"
        "  finally:\n"
        "    'dead_finally_literal'\n"
    )
    padded_annassign = (
        "def h(nums: list[int]) -> int:\n"
        "  _dead_lit: int = 1\n"
        "  _bare_ann: str\n"
        "  acc: int = 0\n"
        "  for k in nums:\n"
        "    if k % 2 == 0:\n"
        "      acc += k * k\n"
        "  return acc\n"
    )
    padded_try_dead_body = (
        "def q(seq):\n"
        "  try:\n"
        "    pass\n"
        "  finally:\n"
        "    res: int = 0\n"
        "    _unused: int = 42\n"
        "    for item in seq:\n"
        "      if item % 2 == 0:\n"
        "        res += item * item\n"
        "    return res\n"
    )
    fps = [extract_ast_fingerprint(src) for src in (base, padded_try_finally, padded_annassign, padded_try_dead_body)]
    assert len({fp.canonical_hash for fp in fps}) == 1
    gram = build_similarity_gram(fps, check_psd=True)
    assert abs(vendi_score_ord2(gram) - 1.0) < 1e-12


def test_12_psd_verification_accepts_valid_gram_and_rejects_non_psd() -> None:
    valid_gram = [
        [1.0, 0.5, 0.25],
        [0.5, 1.0, 0.5],
        [0.25, 0.5, 1.0],
    ]
    ok, min_piv = verify_gram_psd(valid_gram)
    assert ok is True
    assert min_piv >= -1e-9

    non_psd = [
        [1.0, 0.9, 0.9],
        [0.9, 1.0, -0.9],
        [0.9, -0.9, 1.0],
    ]
    ok_bad, min_piv_bad = verify_gram_psd(non_psd)
    assert ok_bad is False
    assert min_piv_bad < 0.0


def test_13_o_n_loo_vas2_matches_naive_submatrix_exact() -> None:
    rng = random.Random(20261129)
    for _ in range(40):
        n = rng.randint(2, 10)
        d = 6
        vecs = [[rng.random() for _ in range(d)] for _ in range(n)]
        gram = [
            [sum(vecs[i][k] * vecs[j][k] for k in range(d)) for j in range(n)]
            for i in range(n)
        ]
        fast = true_loo_vas2(gram)
        full = vendi_score_ord2(gram)
        naive = []
        for idx in range(n):
            sub = [[gram[r][c] for c in range(n) if c != idx] for r in range(n) if r != idx]
            naive.append(full - vendi_score_ord2(sub))
        assert len(fast) == n
        for a, b in zip(fast, naive):
            assert abs(a - b) < 1e-12


def test_14_router_health_rules_and_benchmark_endpoints() -> None:
    st_h, hdr_h, body_h = handle_audit_g82_request("GET", "/audit/g82/health", {}, b"")
    assert st_h == 200
    assert hdr_h["X-Content-Type-Options"] == "nosniff"
    health = json.loads(body_h)
    assert health["status"] == "ok"
    assert health["sarif_version"] == "2.1.0"
    assert health["rule_count"] == len(G82_SARIF_RULES)
    assert health["currency"] == "USD"
    assert health["kural3_chr36_bytes"] == 0

    st_r, _, body_r = handle_audit_g82_request("GET", "/audit/g82/rules", {}, b"")
    assert st_r == 200
    rules_doc = json.loads(body_r)
    assert rules_doc["rule_count"] == 6
    assert {r["id"] for r in rules_doc["rules"]} == {r["id"] for r in G82_SARIF_RULES}

    st_b, _, body_b = handle_audit_g82_request(
        "POST", "/audit/g82/benchmark", {"Content-Type": "application/json"}, b"{}"
    )
    assert st_b == 200
    bench_doc = json.loads(body_b)
    assert bench_doc["verdict"] == "PASS"
    assert len(bench_doc["merkle_root_sha256"]) == 64


def _sample_payload_diverse() -> Dict[str, Any]:
    diverse = [
        {"sample_id": "m_iter", "source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n"},
        {"sample_id": "m_rec", "source": "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n"},
        {"sample_id": "m_comp", "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n"},
        {"sample_id": "m_hof", "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n"},
        {"sample_id": "m_gen", "source": "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n"},
        {"sample_id": "m_match", "source": "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    match v & 1:\n      case 0:\n        acc = acc + (v ** 2)\n      case _:\n        acc = acc + 0\n    i += 1\n  return acc\n"},
    ]
    return {"artifact_uri": "src/pool_g82", "round0_samples": diverse, "roundt_samples": diverse}


def test_15_router_post_audit_g82_json_and_sarif_v210() -> None:
    hdrs = {"Content-Type": "application/json"}
    ok_payload = _sample_payload_diverse()
    st_ok, _, body_ok = handle_audit_g82_request("POST", "/audit/g82", hdrs, json.dumps(ok_payload).encode("utf-8"))
    assert st_ok == 200
    res_ok = json.loads(body_ok)
    assert res_ok["verdict"] == "PASS"
    assert res_ok["report"]["gram_is_psd"] is True
    assert len(res_ok["merkle_root_sha256"]) == 64

    sybil_payload = {
        "artifact_uri": "src/sybil_pool",
        "round0_samples": ok_payload["round0_samples"],
        "roundt_samples": [
            {"sample_id": "s0", "source": "def f0(xs):\n  tot = 0\n  for x in xs:\n    tot += x\n  return tot\n"},
            {"sample_id": "s1", "source": "def f1(ys):\n  try:\n    _pad: int = 1\n    acc: int = 0\n    for y in ys:\n      acc += y\n    return acc\n  finally:\n    pass\n"},
        ],
    }
    st_sarif, hdr_sarif, body_sarif = handle_audit_g82_request(
        "POST", "/audit/g82/sarif", hdrs, json.dumps(sybil_payload).encode("utf-8")
    )
    assert st_sarif == 422
    assert hdr_sarif["Content-Type"] == "application/sarif+json; charset=utf-8"
    sarif_doc = json.loads(body_sarif)
    assert sarif_doc["version"] == "2.1.0"
    run0 = sarif_doc["runs"][0]
    assert run0["columnKind"] == "utf16CodeUnits"
    assert run0["properties"]["verdict"] == "REJECT"
    assert run0["properties"]["currency"] == "USD"
    assert run0["properties"]["kural3_chr36_bytes"] == 0
    assert len(run0["tool"]["driver"]["rules"]) == 6
    found_rules = {r["ruleId"] for r in run0["results"]}
    assert {"PG-G82-SPECTRUM-COLLAPSE", "PG-G82-LOW-VENDI", "PG-G82-SYBIL-CLONE"} <= found_rules

    st_qs, hdr_qs, body_qs = handle_audit_g82_request(
        "POST",
        "/audit/g82?format=sarif&fail_on_findings=false",
        hdrs,
        json.dumps(sybil_payload).encode("utf-8"),
    )
    assert st_qs == 200
    assert hdr_qs["Content-Type"] == "application/sarif+json; charset=utf-8"
    assert json.loads(body_qs)["version"] == "2.1.0"


def test_16_router_fail_closed_security_and_asgi_3_0() -> None:
    hdrs = {"Content-Type": "application/json"}
    # Duplicate JSON key rejected
    st_dup, _, _ = handle_audit_g82_request("POST", "/audit/g82", hdrs, b'{"a": 1, "a": 2}')
    assert st_dup == 422
    # KURAL-3 chr(36) rejected in body and URI
    st_c36_b, _, _ = handle_audit_g82_request("POST", "/audit/g82", hdrs, ("{\"x\":\"" + chr(36) + "1\"}").encode("utf-8"))
    assert st_c36_b == 422
    st_c36_u, _, _ = handle_audit_g82_request("GET", "/audit/g82/health?k=" + chr(36), {}, b"")
    assert st_c36_u == 422
    # Path traversal in artifact_uri rejected
    bad_uri_payload = _sample_payload_diverse()
    bad_uri_payload["artifact_uri"] = "../etc/passwd"
    st_trav, _, _ = handle_audit_g82_request("POST", "/audit/g82/sarif", hdrs, json.dumps(bad_uri_payload).encode("utf-8"))
    assert st_trav == 422
    # Unsupported media type rejected
    st_mt, _, _ = handle_audit_g82_request("POST", "/audit/g82", {"Content-Type": "text/plain"}, b"{}")
    assert st_mt == 415
    # Body overflow rejected
    st_big, _, _ = handle_audit_g82_request("POST", "/audit/g82", hdrs, b"a" * (MAX_HTTP_BODY_BYTES_G82 + 1))
    assert st_big == 413

    # Pure-stdlib ASGI 3.0 invocation test
    async def _run_asgi() -> List[Dict[str, Any]]:
        asgi_app = ProofGateG82ASGIApp()
        sent: List[Dict[str, Any]] = []
        payload_bytes = json.dumps(_sample_payload_diverse()).encode("utf-8")
        delivered = False

        async def _receive() -> Dict[str, Any]:
            nonlocal delivered
            if not delivered:
                delivered = True
                return {"type": "http.request", "body": payload_bytes, "more_body": False}
            return {"type": "http.disconnect"}

        async def _send(msg: Dict[str, Any]) -> None:
            sent.append(msg)

        scope = {
            "type": "http",
            "method": "POST",
            "path": "/audit/g82/sarif",
            "query_string": b"",
            "headers": [(b"content-type", b"application/json")],
        }
        await asgi_app(scope, _receive, _send)
        return sent

    msgs = asyncio.run(_run_asgi())
    assert msgs[0]["type"] == "http.response.start"
    assert msgs[0]["status"] == 200
    sarif_asgi = json.loads(msgs[1]["body"])
    assert sarif_asgi["version"] == "2.1.0"
    assert sarif_asgi["runs"][0]["properties"]["verdict"] == "PASS"

import unittest


class TestProofGateG82SpectrumGachaVendiAstGateUnittest(unittest.TestCase):
    def test_01_01_sybil_clone_collapse_to_vs2_one(self) -> None:
        test_01_sybil_clone_collapse_to_vs2_one()

    def test_02_02_diverse_6_modes_clear_vendi_target(self) -> None:
        test_02_diverse_6_modes_clear_vendi_target()

    def test_03_03_vanilla_sd_collapse_rejected_despite_100pct_pass(self) -> None:
        test_03_vanilla_sd_collapse_rejected_despite_100pct_pass()

    def test_04_04_sybil_attack_arm_rejected(self) -> None:
        test_04_sybil_attack_arm_rejected()

    def test_05_05_true_loo_vas2_separates_unique_mode_from_clones(self) -> None:
        test_05_true_loo_vas2_separates_unique_mode_from_clones()

    def test_06_06_vendi_ord2_scale_invariance(self) -> None:
        test_06_vendi_ord2_scale_invariance()

    def test_07_07_zero_vector_stub_anti_inflation_guard(self) -> None:
        test_07_zero_vector_stub_anti_inflation_guard()

    def test_08_08_gacha_mode_schedule_deterministic_and_balanced(self) -> None:
        test_08_gacha_mode_schedule_deterministic_and_balanced()

    def test_09_09_exact_rational_pbt_200_gram_matrices(self) -> None:
        test_09_exact_rational_pbt_200_gram_matrices()

    def test_10_10_sarif_v210_and_zero_chr36_hygiene(self) -> None:
        test_10_sarif_v210_and_zero_chr36_hygiene()

    def test_11_11_alpha_normalizer_strips_try_finally_and_annassign_dead_padding(self) -> None:
        test_11_alpha_normalizer_strips_try_finally_and_annassign_dead_padding()

    def test_12_12_psd_verification_accepts_valid_gram_and_rejects_non_psd(self) -> None:
        test_12_psd_verification_accepts_valid_gram_and_rejects_non_psd()

    def test_13_13_o_n_loo_vas2_matches_naive_submatrix_exact(self) -> None:
        test_13_o_n_loo_vas2_matches_naive_submatrix_exact()

    def test_14_14_router_health_rules_and_benchmark_endpoints(self) -> None:
        test_14_router_health_rules_and_benchmark_endpoints()

    def test_15_15_router_post_audit_g82_json_and_sarif_v210(self) -> None:
        test_15_router_post_audit_g82_json_and_sarif_v210()

    def test_16_16_router_fail_closed_security_and_asgi_3_0(self) -> None:
        test_16_router_fail_closed_security_and_asgi_3_0()


if __name__ == "__main__":
    unittest.main()
