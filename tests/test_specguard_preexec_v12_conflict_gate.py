#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Comprehensive pytest -W error suite for ProofGate SpecGuard v1.2.0 + /v2/audit/specguard-preexec ASGI/HTTP Router."""
from __future__ import annotations

import ast
import asyncio
from contextlib import redirect_stdout
from http.server import ThreadingHTTPServer
import inspect
import io
import json
import pathlib
import random
import sys
import threading
from typing import Any, Mapping, Sequence
from urllib.error import HTTPError
from urllib.request import Request, urlopen

_THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

try:
    import proofgate.specguard_preexec_v12_conflict_gate as sg
except ImportError:
    import specguard_preexec_v12_conflict_gate as sg


def _invoke_specguard_asgi(
    method: str,
    path: str,
    *,
    query_string: str = "",
    headers: Sequence[tuple[str, str]] = (),
    body_chunks: Sequence[bytes] = (b"",),
) -> tuple[int, dict[str, str], bytes]:
    events_out: list[Mapping[str, Any]] = []
    chunks_list = list(body_chunks) if body_chunks else [b""]

    async def _run() -> None:
        idx = 0

        async def receive() -> Mapping[str, Any]:
            nonlocal idx
            if idx < len(chunks_list):
                chunk = chunks_list[idx]
                idx += 1
                return {"type": "http.request", "body": chunk, "more_body": idx < len(chunks_list)}
            return {"type": "http.request", "body": b"", "more_body": False}

        async def send(msg: Mapping[str, Any]) -> None:
            events_out.append(msg)

        scope = {
            "type": "http",
            "asgi": {"version": "3.0"},
            "http_version": "1.1",
            "method": method,
            "path": path,
            "query_string": query_string.encode("latin-1"),
            "headers": [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in headers],
        }
        await sg.app(scope, receive, send)

    asyncio.run(_run())
    start_ev = next(e for e in events_out if e["type"] == "http.response.start")
    body_bytes = b"".join(e.get("body", b"") for e in events_out if e["type"] == "http.response.body")
    resp_hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in start_ev.get("headers", [])}
    return int(start_ev["status"]), resp_hdrs, body_bytes


def test_kural3_zero_chr36_in_sources_and_outputs() -> None:
    mod_path = pathlib.Path(inspect.getfile(sg))
    test_path = pathlib.Path(__file__).resolve()
    assert mod_path.read_text(encoding="utf-8").count(chr(36)) == 0
    assert test_path.read_text(encoding="utf-8").count(chr(36)) == 0

    st = sg.audit_preexec_specguard_bundle(sg.build_preexec_specguard_selftest_bundle())
    adv = sg.audit_preexec_specguard_bundle(sg.build_preexec_specguard_adversarial_demo_bundle())
    sarif_default = sg.export_preexec_specguard_sarif_v210(adv)
    sarif_opt = sg.export_preexec_specguard_sarif_v210(adv, include_schema_uri=True)
    for obj in (st, adv, sarif_default, sarif_opt):
        dumped = json.dumps(obj, sort_keys=True, ensure_ascii=False, allow_nan=False)
        assert dumped.count(chr(36)) == 0
    assert st["cost_usd"] == "0.0000 USD"
    assert adv["cost_usd"] == "0.0000 USD"


def test_v12_chained_comparisons_and_unary_plus() -> None:
    specs = sg.parse_spec_constraints(
        [{"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"}]
    )
    assertions = sg.extract_test_assertions_from_python(
        "def test_chain():\n"
        "    assert 120 <= score_fn(20) <= 150\n"
        "    assert score_fn(+25) == +105\n"
        "    assert score_fn(--10) == -5\n"
        "    assert 95 >= score_fn(12) >= 10 and score_fn(12) != +50\n"
    )
    assert len(assertions) == 7
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert cert["conflict_count"] == 3
    assert {"SG-CONF-001", "SG-CONF-003"}.issubset({c["rule_id"] for c in cert["certificates"]})

    for bad_chain in ("def t():\n    assert 80 <= f(5) < 80\n", "def t():\n    assert 120 <= f(20) <= 100\n"):
        chain_self = sg.extract_test_assertions_from_python(bad_chain)
        cert_self = sg.PreExecConflictCertifier().certify([], chain_self)
        assert cert_self["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
        assert cert_self["certificates"][0]["rule_id"] == "SG-CONF-002"


def test_v12_unittest_inequalities_and_not_equal() -> None:
    specs = sg.parse_spec_constraints(
        [{"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"}]
    )
    src = (
        "def test_ut(self):\n"
        "    self.assertGreater(score_fn(1), 100)\n"
        "    self.assertGreaterEqual(score_fn(2), 101)\n"
        "    self.assertLess(score_fn(3), 0)\n"
        "    self.assertLessEqual(score_fn(4), -1)\n"
        "    self.assertLess(100, score_fn(5))\n"
        "    self.assertEqual(score_fn(6), 50)\n"
        "    self.assertNotEqual(score_fn(6), 50)\n"
    )
    assertions = sg.extract_test_assertions_from_python(src)
    assert len(assertions) == 7
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert cert["conflict_count"] == 6
    assert {c["rule_id"] for c in cert["certificates"]} == {"SG-CONF-002", "SG-CONF-003"}


def test_v12_typed_keys_bool_int_str_separation() -> None:
    assert sg.make_typed_atom(True) != sg.make_typed_atom(1)
    assert sg.make_typed_atom(1) != sg.make_typed_atom("1")
    assert sg.make_typed_atom(True) != sg.make_typed_atom("1")
    assert sg.make_typed_atom(False) != sg.make_typed_atom(0)
    assert sg.make_typed_atom(0) != sg.make_typed_atom("0")

    specs_mono = sg.parse_spec_constraints([{"cid": "MONO", "kind": "monotone_nondec", "fn_name": "f"}])
    clean_assertions = sg.extract_test_assertions_from_python(
        "def test_distinct_arg_types():\n"
        "    assert f(True) == 900\n"
        "    assert f(1) == 10\n"
        "    assert f('1') == 800\n"
        "    assert f(False) == 700\n"
        "    assert f(0) == 5\n"
        "    assert f('0') == 600\n"
        "    assert f(2) == 20\n"
    )
    cert_clean = sg.PreExecConflictCertifier().certify(specs_mono, clean_assertions)
    assert cert_clean["verdict"] == "CONSISTENT_ALLOW_AGENT"
    assert cert_clean["conflict_count"] == 0

    for pair_src in (
        "def t():\n    assert f(5) == True\n    assert f(5) == 1\n",
        "def t():\n    assert f(5) == 1\n    assert f(5) == '1'\n",
        "def t():\n    assert f(5) == True\n    assert f(5) == '1'\n",
    ):
        ex = sg.extract_test_assertions_from_python(pair_src)
        ce = sg.PreExecConflictCertifier().certify([], ex)
        assert ce["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
        assert ce["certificates"][0]["rule_id"] == "SG-CONF-002"


def test_v12_interval_relational_and_bool_consistency_solver() -> None:
    for src in (
        "def t():\n    assert f(5) > 10\n    assert f(5) < 5\n",
        "def t():\n    assert f(5) == 10\n    assert f(5) != 10\n",
        "def t():\n    assert 10 <= f(5) <= 10\n    assert f(5) != 10\n",
        "def t():\n    assert f(5) == 10\n    assert not (f(5) == 10)\n",
        "def t():\n    assert f(5)\n    assert not f(5)\n",
        "def t():\n    assert f(5) > 0\n    assert not f(5)\n",
        "def t():\n    assert 0 <= f(5) <= 0\n    assert f(5)\n",
    ):
        ex = sg.extract_test_assertions_from_python(src)
        c = sg.PreExecConflictCertifier().certify([], ex)
        assert c["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
        assert c["certificates"][0]["rule_id"] == "SG-CONF-002"

    specs_hi10 = sg.parse_spec_constraints([{"cid": "HI10", "kind": "bound", "fn_name": "f", "lo": "0", "hi": "10"}])
    ex4 = sg.extract_test_assertions_from_python("def t():\n    assert f(5) >= 10\n    assert f(5) != 10\n")
    c4 = sg.PreExecConflictCertifier().certify(specs_hi10, ex4)
    assert c4["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert c4["certificates"][0]["rule_id"] == "SG-CONF-003"


def test_v12_spec_disjoint_bounds_and_invalid_nan_spec_rejection() -> None:
    specs_disjoint = sg.parse_spec_constraints([
        {"cid": "LO50", "kind": "bound", "fn_name": "g", "lo": "50", "hi": "100"},
        {"cid": "HI40", "kind": "bound", "fn_name": "g", "lo": "0", "hi": "40"},
    ])
    c_dis = sg.PreExecConflictCertifier().certify(specs_disjoint, [])
    assert c_dis["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert c_dis["certificates"][0]["rule_id"] == "SG-CONF-005"

    for bad_bound in (True, float("nan"), float("inf"), "nan", "inf"):
        raised = False
        try:
            sg.parse_spec_constraints([{"cid": "BAD", "kind": "bound", "fn_name": "g", "lo": bad_bound}])
        except ValueError:
            raised = True
        assert raised is True


def test_v12_interval_monotonicity_cliff_detection() -> None:
    specs_mono = sg.parse_spec_constraints([{"cid": "MONO_F", "kind": "monotone_nondec", "fn_name": "f"}])
    for cliff_src in (
        "def t():\n    assert 50 <= f(10) <= 70\n    assert 20 <= f(20) <= 40\n",
        "def t():\n    assert f(10) > 50\n    assert f(20) <= 50\n",
        "def t():\n    assert f(10) >= 50\n    assert f(20) <= 50\n    assert f(10) != 50\n",
    ):
        ex = sg.extract_test_assertions_from_python(cliff_src)
        c = sg.PreExecConflictCertifier().certify(specs_mono, ex)
        assert c["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
        assert c["certificates"][0]["rule_id"] == "SG-CONF-001"

    ex_ok = sg.extract_test_assertions_from_python("def t():\n    assert 30 <= f(10) <= 60\n    assert 50 <= f(20) <= 80\n")
    assert sg.PreExecConflictCertifier().certify(specs_mono, ex_ok)["verdict"] == "CONSISTENT_ALLOW_AGENT"


def test_v12_divalgo_dce_preserves_loop_and_branch_live_vars() -> None:
    loop_sub = "def run(n):\n    while n > 1:\n        dead_ann: int = 9\n        n = n - 1\n    return n\n"
    loop_div = "def run(n):\n    while n > 1:\n        n = n // 2\n    return n\n"
    r_loops = sg.DivAlgoVendiGate.evaluate([loop_sub, loop_div], min_vs2=1.05)
    assert r_loops["vs2"] > 1.05 and r_loops["verdict"] == "DIVERSE_ACCEPT"

    br1 = "def f(x):\n    if x > 0:\n        y = x + 1\n    else:\n        y = 0\n    return y\n"
    br2 = "def f(x):\n    if x > 0:\n        y = x * 3\n    else:\n        y = [x]\n    return y\n"
    assert sg.DivAlgoVendiGate.evaluate([br1, br2], min_vs2=1.05)["vs2"] > 1.05


def test_v12_divalgo_dce_skeleton_free_wl12_and_linear_vas2() -> None:
    padded_clones = [
        "def f(x):\n    return x + 1\n",
        '"""module docstring"""\nDEAD_TOP: int = 100\ndef g(y: int) -> int:\n    "inner literal"\n    unused_ann: str = "pad"\n    unused_assign = 42\n    return y + 1\n    unreachable = 99\n',
        "def h(z):\n    try:\n        pass\n    finally:\n        'finally literal pad'\n    if False:\n        return z * 999\n    return z + 1\n",
    ]
    feats0 = sg.DivAlgoVendiGate.extract_algo_features(padded_clones[1])
    for skel in ("Module", "arguments", "arg", "Load", "Store", "Del", "Pass"):
        assert not any(skel in k for k in feats0)

    res_clones = sg.DivAlgoVendiGate.evaluate(padded_clones, min_vs2=2.0)
    assert res_clones["vs1"] == 1.0 and res_clones["vs2"] == 1.0
    assert res_clones["verdict"] == "COLLAPSE_REJECT" and res_clones["error_code"] == "SG-DIV-001"
    assert res_clones["vas2_leave_one_out"] == [0.0, 0.0, 0.0]

    diverse_srcs = sg.build_preexec_specguard_selftest_bundle()["candidates"]
    K, _ = sg.DivAlgoVendiGate.wl12_schur_gram_with_row_norms(diverse_srcs)
    res_div = sg.DivAlgoVendiGate.evaluate(diverse_srcs, min_vs2=3.0)
    assert res_div["verdict"] == "DIVERSE_ACCEPT" and res_div["vs2"] > 3.0 and res_div["vs1"] >= res_div["vs2"]

    _, vs2_full = sg.DivAlgoVendiGate.vendi_scores_from_gram(K)
    n = len(diverse_srcs)
    for idx in range(n):
        sub_K = [[K[i][j] for j in range(n) if j != idx] for i in range(n) if i != idx]
        _, sub_vs2 = sg.DivAlgoVendiGate.vendi_scores_from_gram(sub_K)
        assert abs(res_div["vas2_leave_one_out"][idx] - (vs2_full - sub_vs2)) <= 2e-6


def test_v12_divalgo_fail_closed_empty_candidates_bool_nan_neg_min_vs2() -> None:
    valid_cands = ["def f(x):\n    return x + 1\n", "def g(xs):\n    return [v for v in xs if v]\n"]
    for bad_cands in ([], None, "def f(x): return x", ["def broken(:"], ['"""only docstring"""\npass\n']):
        r = sg.DivAlgoVendiGate.evaluate(bad_cands, min_vs2=1.5)  # type: ignore[arg-type]
        assert r["verdict"] == "ERROR_REJECT" and r["error_code"] == "SG-DIV-002"

    for bad_thr in (True, False, 0, 0.0, -1.5, float("nan"), float("inf"), float("-inf"), "2.0", None):
        r_thr = sg.DivAlgoVendiGate.evaluate(valid_cands, min_vs2=bad_thr)
        assert r_thr["verdict"] == "ERROR_REJECT" and r_thr["error_code"] == "SG-DIV-003"

    for bad_K in ([[1.0, float("nan")], [float("nan"), 1.0]], [[1.0, float("inf")], [float("inf"), 1.0]], [[1.0, 2.0], [2.0, 1.0]], [[True, 0.0], [0.0, 1.0]]):
        raised = False
        try:
            sg.DivAlgoVendiGate.vendi_scores_from_gram(bad_K)  # type: ignore[arg-type]
        except ValueError:
            raised = True
        assert raised is True

    b_empty = sg.build_preexec_specguard_selftest_bundle()
    b_empty["candidates"] = []
    rep_empty = sg.audit_preexec_specguard_bundle(b_empty)
    assert rep_empty["verdict"] == "REJECT" and rep_empty["primary_code"] == "SG-DIV-002"

    rep_empty_dict = sg.audit_preexec_specguard_bundle({})
    assert rep_empty_dict["verdict"] == "REJECT" and "SG-DIV-002" in rep_empty_dict["violations"]

    for bad_b_thr in (True, False, float("nan"), float("inf"), 0, -2.5):
        b_bad_thr = sg.build_preexec_specguard_selftest_bundle()
        b_bad_thr["min_vs2"] = bad_b_thr
        rep_bad_thr = sg.audit_preexec_specguard_bundle(b_bad_thr)
        assert rep_bad_thr["verdict"] == "REJECT" and "SG-DIV-003" in rep_bad_thr["violations"]

    b_low_slot = {"specs": [{"cid": "B", "kind": "bound", "fn_name": "f", "lo": "0", "hi": "10"}], "test_source": "def t():\n    assert f(1) == 5\n", "lean_certificate_pass_pct": 50}
    rep_low = sg.audit_preexec_specguard_bundle(b_low_slot)
    assert rep_low["verdict"] == "REJECT" and rep_low["gate_bps"] == -26000 and rep_low["primary_code"] == "SG-GATE-LOW-SLOT"


def test_v12_sarif_uri_sanitization() -> None:
    for bad_uri in ("javascript:alert(1)", "javascript:alert(1)//..", "../../etc/passwd", "%252e%252e/secret", "foo\nbar", "C:\\win\\x", "proofgate/CON.py", "a/..", "a" + chr(36) + "b.py"):
        clean = sg.sanitize_specguard_sarif_uri(bad_uri)
        assert "javascript:" not in clean.lower()
        assert ".." not in clean
        assert "\n" not in clean
        assert chr(36) not in clean
        assert clean.split(".")[0].upper() != "CON"


def test_v12_five_ring_zero_dunder_supermodular_gate_bps() -> None:
    fn = sg.specguard_divalgo_v12_gate_bps
    assert fn.__code__.co_names == ()
    tree = ast.parse(inspect.getsource(fn))
    banned = (ast.Subscript, ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv, ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    assert not [type(n).__name__ for n in ast.walk(tree) if isinstance(n, banned)]

    dunder_hits = [0]

    class HostileInt(int):
        def __eq__(self, other: object) -> bool:
            dunder_hits[0] += 1; return True

        def __lt__(self, other: object) -> bool:
            dunder_hits[0] += 1; return False

        def __gt__(self, other: object) -> bool:
            dunder_hits[0] += 1; return False

        def __int__(self) -> int:
            dunder_hits[0] += 1; return 90

    class HostileObj:
        def __eq__(self, other: object) -> bool:
            dunder_hits[0] += 1; return True

        def __bool__(self) -> bool:
            dunder_hits[0] += 1; return True

    probes = [True, False, None, 80.0, "80", [80], {80: 1}, HostileInt(80), HostileObj(), -6, 106, 999, -999, float("nan"), float("inf"), 10**20]
    for p in probes:
        for pos in range(5):
            args: list[object] = [80, 80, 80, 80, 80]
            args[pos] = p
            assert fn(*args) == -30000  # type: ignore[arg-type]
    assert dunder_hits[0] == 0

    assert fn(-5, 80, 80, 80, 80) == -29000
    assert fn(105, 80, 80, 80, 80) == -29000
    assert fn(59, 100, 100, 100, 100) == -26000
    assert fn(60, 60, 60, 60, 60) == 4200
    assert fn(90, 90, 90, 90, 90) == 44700
    assert fn(100, 100, 100, 100, 100) == 66200
    assert fn(60, 60, 60, 60, 60) - fn(59, 100, 100, 100, 100) == 30200

    rng = random.Random(20261130)
    for _ in range(2500):
        s = [rng.randint(60, 99) for _ in range(5)]
        i, j = rng.sample(range(5), 2)
        b00 = fn(*s)
        s10 = list(s); s10[i] += 1; b10 = fn(*s10)
        s01 = list(s); s01[j] += 1; b01 = fn(*s01)
        s11 = list(s); s11[i] += 1; s11[j] += 1; b11 = fn(*s11)
        assert b10 - b00 >= 150 and (b11 - b10 - b01 + b00) == 2


def test_v12_asgi_and_http_router_smoke_and_hostile_matrix() -> None:
    # GET health & rules
    st_h, hdr_h, raw_h = _invoke_specguard_asgi("GET", "/v2/audit/specguard-preexec/health")
    assert st_h == 200 and raw_h.count(36) == 0 and hdr_h["x-content-type-options"] == "nosniff"
    doc_h = json.loads(raw_h.decode("utf-8"))
    assert doc_h["pure_ast_5ring_gate_witness"]["selftest_bps"] == 44700
    assert doc_h["pure_ast_5ring_gate_witness"]["co_names_empty"] is True

    st_r, _, raw_r = _invoke_specguard_asgi("GET", "/v2/audit/specguard-preexec/rules")
    assert st_r == 200 and json.loads(raw_r.decode("utf-8"))["rule_count"] == 9

    # POST selftest -> 200 ACCEPT
    st_ok, _, raw_ok = _invoke_specguard_asgi(
        "POST", "/v2/audit/specguard-preexec",
        headers=[("Content-Type", "application/json")],
        body_chunks=[b'{"preset":"selftest","include_sarif":true}'],
    )
    assert st_ok == 200 and raw_ok.count(36) == 0
    doc_ok = json.loads(raw_ok.decode("utf-8"))
    assert doc_ok["verdict"] == "ACCEPT" and doc_ok["gate_bps"] == 44700
    assert doc_ok["sarif_v210"]["runs"][0]["columnKind"] == "utf16CodeUnits"

    # POST adversarial SARIF -> 422 with fail_on_findings=true (default), 200 with ?fail_on_findings=false
    st_adv, hdr_adv, raw_adv = _invoke_specguard_asgi(
        "POST", "/v2/audit/specguard-preexec/sarif",
        headers=[("Content-Type", "application/json")],
        body_chunks=[b'{"preset":"adversarial_demo"}'],
    )
    assert st_adv == 422 and raw_adv.count(36) == 0 and "application/sarif+json" in hdr_adv["content-type"]

    st_adv_200, _, _ = _invoke_specguard_asgi(
        "POST", "/v2/audit/specguard-preexec/sarif",
        query_string="fail_on_findings=false",
        headers=[("Content-Type", "application/json")],
        body_chunks=[b'{"preset":"adversarial_demo"}'],
    )
    assert st_adv_200 == 200

    # Hostile HTTP status matrix: 404, 405, 415, 413, 400, 422 (dup key, NaN, chr36, string-bool coercion)
    assert _invoke_specguard_asgi("GET", "/v2/audit/unknown")[0] == 404
    assert _invoke_specguard_asgi("GET", "/v2/audit/specguard-preexec")[0] == 405
    assert _invoke_specguard_asgi("POST", "/v2/audit/specguard-preexec/health")[0] == 405
    assert _invoke_specguard_asgi("DELETE", "/v2/audit/specguard-preexec")[0] == 405
    assert _invoke_specguard_asgi("POST", "/v2/audit/specguard-preexec", headers=[("Content-Type", "text/plain")], body_chunks=[b"{}"])[0] == 415
    assert _invoke_specguard_asgi("POST", "/v2/audit/specguard-preexec", headers=[("Content-Type", "application/json")], body_chunks=[b" " * 140_000, b" " * 140_000])[0] == 413
    for bad_400 in (b"{broken", b"\xff\xfe", b"[1,2,3]"):
        assert _invoke_specguard_asgi("POST", "/v2/audit/specguard-preexec", headers=[("Content-Type", "application/json")], body_chunks=[bad_400])[0] == 400
    for bad_422 in (
        b'{"preset":"selftest","preset":"adversarial_demo"}',
        b'{"min_vs2":NaN}',
        b'{"min_vs2":Infinity}',
        b'{"note":"' + bytes([36]) + b'1"}',
        b'{"preset":"selftest","fail_on_findings":"false"}',
        b'{"preset":true}',
        b'{"candidates":[]}',
        b'{"preset":"selftest","min_vs2":false}',
    ):
        st_c, _, b_c = _invoke_specguard_asgi("POST", "/v2/audit/specguard-preexec", headers=[("Content-Type", "application/json")], body_chunks=[bad_422])
        assert st_c == 422 and b_c.count(36) == 0


def test_v12_live_http_socket_lifespan_and_cli() -> None:
    sent_ls: list[Mapping[str, Any]] = []

    async def _lifespan() -> None:
        evs = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]
        idx = 0

        async def recv() -> Mapping[str, Any]:
            nonlocal idx
            ev = evs[idx]; idx += 1
            return ev

        async def snd(m: Mapping[str, Any]) -> None:
            sent_ls.append(m)

        await sg.app({"type": "lifespan"}, recv, snd)

    asyncio.run(_lifespan())
    assert [m["type"] for m in sent_ls] == ["lifespan.startup.complete", "lifespan.shutdown.complete"]

    srv = ThreadingHTTPServer(("127.0.0.1", 0), sg.SpecGuardPreExecV12HTTPHandler)
    port = srv.server_address[1]
    th = threading.Thread(target=srv.serve_forever, daemon=True)
    th.start()
    try:
        with urlopen(f"http://127.0.0.1:{port}/v2/audit/specguard-preexec/health", timeout=5.0) as resp:
            assert resp.status == 200
            raw = resp.read()
            assert raw.count(36) == 0 and json.loads(raw.decode("utf-8"))["engine_version"] == "1.2.0"

        req_err = Request(
            f"http://127.0.0.1:{port}/v2/audit/specguard-preexec",
            data=b'{"candidates":[]}',
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        raised_422 = False
        try:
            urlopen(req_err, timeout=5.0)
        except HTTPError as exc:
            raised_422 = exc.code == 422
        assert raised_422 is True
    finally:
        srv.shutdown()
        srv.server_close()
        th.join(timeout=2.0)

    buf_ok = io.StringIO()
    with redirect_stdout(buf_ok):
        assert sg.main(["--self-test"]) == 0
    assert json.loads(buf_ok.getvalue())["verdict"] == "ACCEPT"



def test_v12_blg_3e4a1215_3gpp_gsm7_extension_and_strict_workload_guard() -> None:
    from proofgate import specguard_preexec_v12_conflict_gate as m
    from pathlib import Path
    from proofgate import live_v241_specguard_unified_asgi_router as u

    # Check zero chr(36) on unified v2.4.1 router as well
    u_bytes = Path(u.__file__).read_bytes()
    assert u_bytes.count(36) == 0

    # SMS-D1 closure: 75-char ASCII alert with [Alpess] (73 basic + 2 ext = 77 <= 160 septets -> 1 GSM-7 segment)
    bracket_msg = "[Alpess] Teslimat kodunuz: 482910. Iyi gunler dileriz, tesekkur ederiz!!!!!"
    assert len(bracket_msg) == 75
    r_br = m.sms_segment_count_3gpp_v12(bracket_msg)
    assert r_br["encoding"] == "GSM-7"
    assert r_br["ext_count"] == 2
    assert r_br["septet_count"] == 77
    assert r_br["segments"] == 1

    # Normalization preserves [Alpess] brackets while mapping Turkish diacritics
    tr_bracket = "[Alpess] Kargonuz \u00e7\u0131kt\u0131, do\u011frulama kodu: 482910."
    norm = m.normalize_turkish_preserving_gsm7_ext_v12(tr_bracket)
    assert norm.startswith("[Alpess] Kargonuz cikti, dogrulama")
    assert m.sms_segment_count_3gpp_v12(norm)["encoding"] == "GSM-7"

    # 3GPP 160 -> 161 septet boundary (158 basic + 1 ext = 160 septets -> 1 seg; 159 basic + 1 ext = 161 -> 2 segs)
    assert m.sms_segment_count_3gpp_v12("A" * 158 + "[")["segments"] == 1
    assert m.sms_segment_count_3gpp_v12("A" * 159 + "[")["segments"] == 2

    # SMS-D2 closure: bool, NaN, and out-of-range rates rejected fail-closed
    for bad_kwargs in [
        {"otp_attempts": True, "otp_conversion_rate": 0.5, "transactional_sms": 0, "failed_rate": 0.0, "avg_segments": 1},
        {"otp_attempts": 100, "otp_conversion_rate": -0.2, "transactional_sms": 0, "failed_rate": 0.0, "avg_segments": 1},
        {"otp_attempts": 100, "otp_conversion_rate": float("nan"), "transactional_sms": 0, "failed_rate": 0.0, "avg_segments": 1},
        {"otp_attempts": 100, "otp_conversion_rate": 0.5, "transactional_sms": 0, "failed_rate": 0.0, "avg_segments": 1, "us_carrier_mix_fee": -0.01},
    ]:
        raised = False
        try:
            m.validate_sms_workload_strict_v12(**bad_kwargs)
        except (TypeError, ValueError):
            raised = True
        assert raised, f"Expected fail-closed rejection for {bad_kwargs}"


def test_v241_unified_router_specguard_and_validator_defects_d01_d10() -> None:
    import asyncio
    import json
    from pathlib import Path
    from proofgate import live_v241_specguard_unified_asgi_router as u

    # Standalone /v2/audit/health & /v2/audit/specguard-preexec via ASGI 3.0
    st, hdrs, body = u.handle_unified_v241_http("GET", "/v2/audit/health", {}, b"")
    assert st == 200
    doc = json.loads(body.decode("utf-8"))
    assert doc["router_version"] == "2.4.1"
    assert doc["engines"]["specguard_preexec_v12"]["selftest_gate_bps"] == 44700
    assert doc["engines"]["specguard_preexec_v12"]["max_gate_witness_bps"] == 66200
    assert doc["chr36"] == 0

    st_sg, _, body_sg = u.handle_unified_v241_http(
        "POST",
        "/v2/audit/specguard-preexec",
        {"Content-Type": "application/json"},
        b'{"preset": "selftest"}',
    )
    assert st_sg == 200
    sg_doc = json.loads(body_sg.decode("utf-8"))
    assert sg_doc["verdict"] == "ACCEPT" and sg_doc["gate_bps"] == 44700

    # Verify all UR-V241-D01..D09 validators deterministically raise ValueError on adversarial payloads
    for bad_ohsf in [
        {"calibration_scores": ["1/2"], "candidates": [{}]},  # D01
        {"calibration_groups": {"0": [{}]}, "test_scores": ["1/2"]},  # D02
        {"calibration_scores": ["1/2"], "delayed_feedback": "bad", "test_scores": ["1/2"]},  # D03
        {"calibration_scores": ["1/2"], "calibration_propensities": ["0"], "pi_floor": "0", "test_scores": ["1/2"]},  # D04
        {"calibration_scores": ["1/2"], "calibration_weights": ["0"], "test_scores": ["1/2"]},  # D05
        {"current_step": True, "test_scores": ["1/2"]},  # D06a
        {"enable_closed_ebh": "false", "test_scores": ["1/2"]},  # D06b
        {"test_groups": [True], "test_scores": ["1/2"]},  # D06c
    ]:
        raised = False
        try:
            u.validate_ohsf_payload_v241(bad_ohsf)
        except ValueError:
            raised = True
        assert raised, f"OHSF validator missed {bad_ohsf}"

    for bad_briar, qs in [
        ({"nodes": [{"node_id": True}]}, ""),  # D07
        ({"artifact_uri": "javascript:alert(1)//.."}, ""),  # D08
        ({"fail_on_findings": "false"}, ""),  # D09 body string bool
        ({}, "fail_on_findings=maybe"),  # D09 query invalid bool
    ]:
        raised = False
        try:
            u.validate_briar_payload_v241(bad_briar, qs)
        except ValueError:
            raised = True
        assert raised, f"BRIAR validator missed {bad_briar} / {qs}"

    # Verify ASGI 3.0 lifespan + HTTP call on ProofGateUnifiedV241ASGIApp
    async def _run_asgi() -> int:
        sent = []
        reqs = [
            {"type": "http.request", "body": b'{"preset":"adversarial_demo"}', "more_body": False}
        ]
        async def recv():
            return reqs.pop(0)
        async def send(msg):
            sent.append(msg)
        await u.app(
            {
                "type": "http",
                "method": "POST",
                "path": "/v2/audit/specguard-preexec/sarif",
                "query_string": b"",
                "headers": [(b"content-type", b"application/json")],
            },
            recv,
            send,
        )
        assert sent[0]["status"] == 422
        hdr_map = dict(sent[0]["headers"])
        assert b"application/sarif+json" in hdr_map[b"content-type"]
        assert sent[1]["body"].count(36) == 0
        return sent[0]["status"]

    assert asyncio.run(_run_asgi()) == 422


import unittest as _pg_unittest


class TestSpecGuardPreExecV12ConflictGate(_pg_unittest.TestCase):
    def test_kural3_zero_chr36_in_sources_and_outputs_case(self) -> None:
        test_kural3_zero_chr36_in_sources_and_outputs()

    def test_v12_chained_comparisons_and_unary_plus_case(self) -> None:
        test_v12_chained_comparisons_and_unary_plus()

    def test_v12_unittest_inequalities_and_not_equal_case(self) -> None:
        test_v12_unittest_inequalities_and_not_equal()

    def test_v12_typed_keys_bool_int_str_separation_case(self) -> None:
        test_v12_typed_keys_bool_int_str_separation()

    def test_v12_interval_relational_and_bool_consistency_solver_case(self) -> None:
        test_v12_interval_relational_and_bool_consistency_solver()

    def test_v12_spec_disjoint_bounds_and_invalid_nan_spec_rejection_case(self) -> None:
        test_v12_spec_disjoint_bounds_and_invalid_nan_spec_rejection()

    def test_v12_interval_monotonicity_cliff_detection_case(self) -> None:
        test_v12_interval_monotonicity_cliff_detection()

    def test_v12_divalgo_dce_preserves_loop_and_branch_live_vars_case(self) -> None:
        test_v12_divalgo_dce_preserves_loop_and_branch_live_vars()

    def test_v12_divalgo_dce_skeleton_free_wl12_and_linear_vas2_case(self) -> None:
        test_v12_divalgo_dce_skeleton_free_wl12_and_linear_vas2()

    def test_v12_divalgo_fail_closed_empty_candidates_bool_nan_neg_min_vs2_case(self) -> None:
        test_v12_divalgo_fail_closed_empty_candidates_bool_nan_neg_min_vs2()

    def test_v12_sarif_uri_sanitization_case(self) -> None:
        test_v12_sarif_uri_sanitization()

    def test_v12_five_ring_zero_dunder_supermodular_gate_bps_case(self) -> None:
        test_v12_five_ring_zero_dunder_supermodular_gate_bps()

    def test_v12_asgi_and_http_router_smoke_and_hostile_matrix_case(self) -> None:
        test_v12_asgi_and_http_router_smoke_and_hostile_matrix()

    def test_v12_live_http_socket_lifespan_and_cli_case(self) -> None:
        test_v12_live_http_socket_lifespan_and_cli()

    def test_v12_blg_3e4a1215_3gpp_gsm7_extension_and_strict_workload_guard_case(self) -> None:
        test_v12_blg_3e4a1215_3gpp_gsm7_extension_and_strict_workload_guard()

    def test_v241_unified_router_specguard_and_validator_defects_d01_d10_case(self) -> None:
        test_v241_unified_router_specguard_and_validator_defects_d01_d10()


if __name__ == "__main__":
    _pg_unittest.main()
