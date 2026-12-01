#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hermetic pytest suite for ProofGate-Live v2.6.0 Trilogy-6 Unified Router.

Package: FLEX-202611291416-EEA09B | Topic: KONU-4-ONCU-ARGE-VITRIN
Covers PGLIVE-V26-T6-D01..D12, ASGI 3.0, FastAPI parity, SARIF v2.1.0, 12-Op Vendi/e-BH,
Dyadic Sybil Twin Positivity Paradox (6+2 PSD witness), Pure-AST 5/6-ring gates, and KURAL-3.
Zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import asyncio
from fractions import Fraction
import io
import json
import pathlib
import random
from typing import Any, Dict, List

from proofgate import live_v260_trilogy6_parserdiff_unified_router as v260

JSON_HDR = {"Content-Type": "application/json"}


def _post_json(path: str, payload: Dict[str, Any], extra_headers: Dict[str, str] | None = None):
    hdrs = dict(JSON_HDR)
    if extra_headers:
        hdrs.update(extra_headers)
    raw = json.dumps(payload).encode("utf-8")
    st, resp_hdrs, body = v260.handle_unified_v260_http("POST", path, hdrs, raw)
    return st, resp_hdrs, json.loads(body.decode("utf-8"))


def test_01_d01_left_shift_commuted_and_chained_repeat_bombs_closed() -> None:
    bombs = [
        "x = [0] * (1 << 25)\n",
        "x = (10 ** 7) * [0]\n",
        "x = ([0] * 2000) * 2000\n",
        "x = [0 for _ in range(5000)] * 500\n",
        "k = 2000000\nx = b'a' * k\n",
    ]
    for src in bombs:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"python_source": src})
        assert st == 422, f"Expected 422 for {src!r}, got {st}"
        assert res["verdict"] == "REJECT"
        assert res["primary_code"] == "REJECT_CLOAK_MEMORY_ALLOC_BOMB"
        assert "REJECT_CLOAK_MEMORY_ALLOC_BOMB" in res["violations"]
        assert res["gate_5ring_bps"] == -26000
        assert res["gate_6ring_bps"] == -27000

    st_ok, _, res_ok = _post_json("/v1/audit/trilogy6-core-v21", {"python_source": "x = [0] * (1 << 8)\n"})
    assert st_ok == 200 and res_ok["verdict"] == "ACCEPT"


def test_02_d02_infix_pow_none_alias_starred_and_to_bytes_closed() -> None:
    pow_and_bytes_bombs = [
        ("x = 2 ** 10000000\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
        ("n = None\nx = pow(2, 10000000, n)\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
        ("a, n = 1, None\nx = pow(3, 50000, mod=n)\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
        ("x = pow(2, *(10000000,))\n", "REJECT_CLOAK_EXPONENTIAL_BOMB"),
        ("x = (1).to_bytes(10_000_000, 'big')\n", "REJECT_CLOAK_MEMORY_ALLOC_BOMB"),
    ]
    for src, expected_code in pow_and_bytes_bombs:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"python_source": src})
        assert st == 422
        assert res["verdict"] == "REJECT"
        assert res["primary_code"] == expected_code
        assert expected_code in res["violations"]

    # Safe polynomial powers and true modular exponentiation must pass without false positives
    safe_py = "def poly_mod(x: int) -> int:\n    return (x ** 3) + pow(2, 10000000, 1000000007)\n"
    st_safe, _, res_safe = _post_json("/v1/audit/trilogy6-core-v21", {"python_source": safe_py})
    assert st_safe == 200 and res_safe["verdict"] == "ACCEPT"


def test_03_d03_split_brain_verdict_contradiction_eliminated() -> None:
    reject_cases = [
        {"lean_source": "theorem cheat : False := by sorry"},
        {"python_source": "k = 2000000\nx = b'z' * k\n"},
        {"slsa_statement": {"subject": []}},
        {"lean_source": "theorem ok : 1 = 1 := rfl", "artifact_uri": "../../etc/passwd"},
        {"jcs_document": {"big": 10 ** 22}},
        {"lean_source": "theorem ok : 1 = 1 := rfl", "include_sybil_clone": True},
    ]
    for payload in reject_cases:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", payload)
        assert st == 422
        assert res["verdict"] == "REJECT"
        assert res["passed"] is False
        assert res["primary_code"] != "TRILOGY6_ACCEPT"
        assert len(res["violations"]) == res["finding_count"] >= 1
        assert res["gate_6ring_bps"] == -27000


def test_04_d04_comment_glued_tokens_and_unterminated_comment_closed() -> None:
    attacks = [
        ("theorem cheat : False := by/-x-/sorry", "REJECT_LEAN_SORRY_OR_ADMIT"),
        ("axiom/-x-/magic : False\ntheorem t : False := magic", "REJECT_LEAN_CUSTOM_AXIOM"),
        ("set_option/-x-/autoImplicit true\ntheorem t : 1 = 1 := rfl", "REJECT_AUTO_IMPLICIT_REENABLED"),
        ("/- unterminated block comment\ntheorem ok : 1 = 1 := rfl", "REJECT_LEAN_UNTERMINATED_BLOCK_COMMENT"),
    ]
    for lsrc, exp_code in attacks:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": lsrc})
        assert st == 422 and res["verdict"] == "REJECT"
        assert exp_code in res["violations"]


def test_05_d05_escaped_quote_char_and_raw_string_lexer_closed() -> None:
    char_hijack = (
        "def q : Char := '\\\"'\n"
        "axiom magic : False\n"
        "theorem t : False := by sorry\n"
        "def q2 : Char := '\\\"'\n"
    )
    st1, _, res1 = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": char_hijack})
    assert st1 == 422 and "REJECT_LEAN_CUSTOM_AXIOM" in res1["violations"] and "REJECT_LEAN_SORRY_OR_ADMIT" in res1["violations"]

    raw_str_hijack = (
        'def s := r#"hello \\"#\n'
        "axiom magic : False\n"
        "theorem bad : False := magic\n"
        'def s2 := "end"\n'
    )
    st2, _, res2 = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": raw_str_hijack})
    assert st2 == 422 and "REJECT_LEAN_CUSTOM_AXIOM" in res2["violations"]

    # Primed Lean 4 identifiers and valid char literals must pass cleanly
    primed_clean = (
        "def quoteChar : Char := '\\\"'\n"
        "theorem add_zero' (x' y' : Nat) : x' + y' = x' + y' := rfl\n"
    )
    st3, _, res3 = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": primed_clean})
    assert st3 == 200 and res3["verdict"] == "ACCEPT"


def test_06_d06_lean4_string_interpolation_splices_audited() -> None:
    interp_attacks = [
        'def sneak : String := s!"val={(by sorry : Nat)}"',
        'def fast : String := f!"res={Lean.ofReduceBool true}"',
        'def nested : String := m!"outer={{let _ : False := sorry; 1}}"',
    ]
    for lsrc in interp_attacks:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": lsrc})
        assert st == 422 and res["verdict"] == "REJECT"

    # Plain string literals mentioning sorry/axiom must NOT trigger false positives
    plain_str = 'def msg : String := "never use sorry or axiom in Lean proofs"\ntheorem ok : 1 = 1 := rfl\n'
    st_ok, _, res_ok = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": plain_str})
    assert st_ok == 200 and res_ok["verdict"] == "ACCEPT"


def test_07_d07_comment_attribute_false_positive_eliminated() -> None:
    commented_attr = (
        "-- note about @[simp attribute without closing bracket\n"
        "/- another @[extern unclosed comment -/\n"
        "theorem clean_refl (n : Nat) : n = n := rfl\n"
    )
    st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": commented_attr})
    assert st == 200 and res["verdict"] == "ACCEPT" and res["finding_count"] == 0


def test_08_d08_compiler_trust_unsafe_ffi_and_guillemets_closed() -> None:
    kernel_bypasses = [
        ("theorem fast_lie : 1 = 2 := by native_decide", "REJECT_LEAN_COMPILER_TRUST_BYPASS"),
        ("theorem g_nd : 1 = 2 := by \u00abnative_decide\u00bb", "REJECT_LEAN_COMPILER_TRUST_BYPASS"),
        ("theorem g_sr : False := \u00absorry\u00bb", "REJECT_LEAN_SORRY_OR_ADMIT"),
        ("@[extern \"c_abort\"] opaque boom : False", "REJECT_LEAN_UNSAFE_OR_FFI_BYPASS"),
        ("@[implemented_by fakeFn] def realFn : Nat := 0", "REJECT_LEAN_UNSAFE_OR_FFI_BYPASS"),
        ("unsafe def badRec : Nat := badRec", "REJECT_LEAN_UNSAFE_OR_FFI_BYPASS"),
    ]
    for lsrc, exp_code in kernel_bypasses:
        st, _, res = _post_json("/v1/audit/trilogy6-core-v21", {"lean_source": lsrc})
        assert st == 422 and exp_code in res["violations"]


def test_09_d09_sarif_v210_uri_confinement_and_schema_error_contract() -> None:
    for bad_uri in ("../../etc/passwd", "\u200bjavascript:alert(1)", "C:\\Windows\\System32\\cmd.exe"):
        st, hdrs, sdoc = _post_json(
            "/v1/audit/trilogy6-core-v21/sarif",
            {"lean_source": "theorem ok : 1 = 1 := rfl", "artifact_uri": bad_uri},
        )
        assert st == 422
        assert "application/sarif+json" in hdrs["Content-Type"]
        assert sdoc["version"] == "2.1.0"
        r0 = sdoc["runs"][0]["results"][0]
        assert r0["ruleId"] == "PG-CORE21-004"
        loc_uri = r0["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        assert loc_uri == v260.SAFE_FALLBACK_URI_V260
        assert "_parent_" not in loc_uri and "javascript" not in loc_uri

    # Even vacuous empty `{}` on `/sarif` must return valid SARIF v2.1.0
    st_vac, hdr_vac, sdoc_vac = _post_json("/v1/audit/trilogy6-core-v21/sarif", {})
    assert st_vac == 422 and "application/sarif+json" in hdr_vac["Content-Type"]
    assert sdoc_vac["runs"][0]["results"][0]["ruleId"] == "PG-CORE21-006"


def test_10_d10_twelve_operator_vendi_ebh_and_dyadic_sybil_paradox() -> None:
    port = v260.evaluate_trilogy6_v260_portfolio()
    assert port["operator_count"] == 12
    assert port["verdict"] == "ACCEPT"
    assert port["vs_1"] >= 8.0
    assert port["vs_2"] >= 6.0
    assert port["qvs_2"] >= 3.0
    assert port["min_eigenvalue"] > 0.0
    assert port["closed_ebh"]["nonempty_subsets_checked"] == 4095
    assert port["closed_ebh"]["closed_ebh_k"] == 12

    # Exact 8x8 PSD witness from Lean Theorems 17-22: 6 genuine ops (b=0.6) + 2 identical Sybil twins (K_67=1.0)
    k_mat = [[0.0] * 8 for _ in range(8)]
    for i in range(6):
        for j in range(6):
            k_mat[i][j] = 1.0 if i == j else 0.6
    k_mat[6][6] = k_mat[7][7] = k_mat[6][7] = k_mat[7][6] = 1.0
    syb = v260.op_dyadic_frobenius_sybil_detector(k_mat, [1.0] * 8)
    assert abs(syb["vs_2"] - (40.0 / 13.0)) < 1e-5
    assert abs(syb["vas_2_scores"][0] - (55.0 / 1053.0)) < 1e-5
    assert abs(syb["vas_2_scores"][6] - (375.0 / 1157.0)) < 1e-5
    # Pure LOO VAS_2 misses both clones (loo_only_sybil_indices == []), whereas dual guard catches [6, 7]!
    assert syb["loo_only_sybil_indices"] == []
    assert syb["sybil_indices"] == [6, 7]
    assert syb["verdict"] == "REJECT"

    # Custom operator_sources audit via HTTP endpoint
    custom_ops = {
        "OpA": "def fa(x):\n    return x + 1\n",
        "OpB": "def fb(x):\n    return x + 1\n",  # exact structural clone
        "OpC": "def fc(items):\n    out = []\n    for z in items:\n        if z > 0:\n            out.append(z * 2)\n    return out\n",
    }
    st_c, _, res_c = _post_json("/v1/audit/trilogy6-core-v21", {"operator_sources": custom_ops})
    assert st_c == 422 and res_c["primary_code"] == "REJECT_TRILOGY6_OPERATOR_VENDI_OR_DYADIC_SYBIL"


def test_11_d11_asgi3_lifespan_disconnect_and_fastapi_parity() -> None:
    async def _run_asgi() -> None:
        asgi_app = v260.ProofGateUnifiedV260ASGIApp()
        sent: List[Dict[str, Any]] = []
        it = iter([{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}])
        await asgi_app({"type": "lifespan"}, lambda: asyncio.sleep(0, result=next(it)), lambda m: asyncio.sleep(0, result=sent.append(m)))
        assert [m["type"] for m in sent] == ["lifespan.startup.complete", "lifespan.shutdown.complete"]

        # HTTP POST via ASGI
        body = json.dumps({"lean_source": "theorem ok : 1 = 1 := rfl"}).encode("utf-8")
        http_sent: List[Dict[str, Any]] = []
        ev_it = iter([{"type": "http.request", "body": body, "more_body": False}])
        scope = {
            "type": "http",
            "method": "POST",
            "path": "/v1/audit/trilogy6-core-v21",
            "query_string": b"include_sarif=true",
            "headers": [(b"content-type", b"application/json"), (b"content-length", str(len(body)).encode())],
        }
        await asgi_app(scope, lambda: asyncio.sleep(0, result=next(ev_it)), lambda m: asyncio.sleep(0, result=http_sent.append(m)))
        assert http_sent[0]["status"] == 200
        parsed = json.loads(http_sent[1]["body"].decode("utf-8"))
        assert parsed["verdict"] == "ACCEPT" and "sarif_v210" in parsed

    asyncio.run(_run_asgi())

    # Malformed Content-Length in Cloud Run ThreadedHTTPServer adapter must return 400 (not silent b'')
    class _DummyHandler:
        path = "/v1/audit/trilogy6-core-v21"
        rfile = io.BytesIO(b"{}")

        class headers:
            @staticmethod
            def items():
                return [("Content-Type", "application/json"), ("Content-Length", "abc")]

            @staticmethod
            def get_all(name: str):
                return ["abc"] if name.lower() == "content-length" else []

    st_bad_cl, _, b_bad_cl = v260.dispatch_v260_cloudrun_post_handler(_DummyHandler())
    assert st_bad_cl == 400 and json.loads(b_bad_cl.decode())["error"] == "BAD_CONTENT_LENGTH"

    # FastAPI APIRouter parity if fastapi is installed in environment
    try:
        from fastapi import FastAPI
        from fastapi.testclient import TestClient
    except Exception:
        return
    fa = FastAPI()
    fa.include_router(v260.build_v260_fastapi_router())
    client = TestClient(fa)
    r_h = client.get("/v2/audit/health")
    assert r_h.status_code == 200 and r_h.json()["router_version"] == "2.6.0"
    r_t6 = client.post("/v1/audit/trilogy6-core-v21", json={"lean_source": "theorem ok : 2 + 2 = 4 := rfl"})
    assert r_t6.status_code == 200 and r_t6.json()["verdict"] == "ACCEPT"
    r_bad = client.post("/check-core-v21", json={"lean_source": "theorem bad : False := by/-c-/sorry"})
    assert r_bad.status_code == 422 and r_bad.json()["primary_code"] == "REJECT_LEAN_SORRY_OR_ADMIT"


def test_12_d12_multiline_distinct_fingerprints_pure_ast_and_kural3() -> None:
    multi_src = "-- header\ntheorem bad_one : False := by sorry\n\ntheorem good : 1 = 1 := rfl\n\ntheorem bad_two : False := by sorry\n"
    st, _, sdoc = _post_json("/v1/audit/trilogy6-core-v21/sarif", {"lean_source": multi_src})
    assert st == 422
    results = sdoc["runs"][0]["results"]
    assert len(results) == 2
    ln0 = results[0]["locations"][0]["physicalLocation"]["region"]["startLine"]
    ln1 = results[1]["locations"][0]["physicalLocation"]["region"]["startLine"]
    fp0 = results[0]["partialFingerprints"]["primaryLocationLineHash"]
    fp1 = results[1]["partialFingerprints"]["primaryLocationLineHash"]
    assert (ln0, ln1) == (2, 6)
    assert fp0 != fp1

    # Pure-AST gate inspection & hostile int subclass immunity
    assert v260.proofgate_core_v21_trilogy6_5ring_gate_bps.__code__.co_names == ()
    assert v260.proofgate_core_v21_trilogy6_6ring_gate_bps.__code__.co_names == ()

    class EvilInt(int):
        hits = 0

        def __lt__(self, other: object) -> bool:
            EvilInt.hits += 1
            return False

    assert v260.proofgate_core_v21_trilogy6_6ring_gate_bps(EvilInt(90), 90, 90, 90, 90, 90) == -30000
    assert EvilInt.hits == 0
    assert v260.proofgate_core_v21_trilogy6_5ring_gate_bps(86, 86, 86, 999, 86) == -30000

    rng = random.Random(20261130)
    for _ in range(3000):
        u = [rng.randint(60, 100) for _ in range(6)]
        if u[0] < 100 and u[1] < 100:
            f00 = v260.proofgate_core_v21_trilogy6_6ring_gate_bps(u[0], u[1], u[2], u[3], u[4], u[5])
            f10 = v260.proofgate_core_v21_trilogy6_6ring_gate_bps(u[0] + 1, u[1], u[2], u[3], u[4], u[5])
            f01 = v260.proofgate_core_v21_trilogy6_6ring_gate_bps(u[0], u[1] + 1, u[2], u[3], u[4], u[5])
            f11 = v260.proofgate_core_v21_trilogy6_6ring_gate_bps(u[0] + 1, u[1] + 1, u[2], u[3], u[4], u[5])
            assert f11 - f10 - f01 + f00 == 2

    # KURAL-3 zero ASCII-36 byte audit across module and test file
    mod_path = pathlib.Path(v260.__file__)
    assert mod_path.read_bytes().count(36) == 0
    assert pathlib.Path(__file__).read_bytes().count(36) == 0


import unittest as _pg_unittest


class TestProofGateLiveV260Trilogy6Router(_pg_unittest.TestCase):
    def test_01_d01_left_shift_commuted_and_chained_repeat_bombs_closed_case(self) -> None:
        test_01_d01_left_shift_commuted_and_chained_repeat_bombs_closed()

    def test_02_d02_infix_pow_none_alias_starred_and_to_bytes_closed_case(self) -> None:
        test_02_d02_infix_pow_none_alias_starred_and_to_bytes_closed()

    def test_03_d03_split_brain_verdict_contradiction_eliminated_case(self) -> None:
        test_03_d03_split_brain_verdict_contradiction_eliminated()

    def test_04_d04_comment_glued_tokens_and_unterminated_comment_closed_case(self) -> None:
        test_04_d04_comment_glued_tokens_and_unterminated_comment_closed()

    def test_05_d05_escaped_quote_char_and_raw_string_lexer_closed_case(self) -> None:
        test_05_d05_escaped_quote_char_and_raw_string_lexer_closed()

    def test_06_d06_lean4_string_interpolation_splices_audited_case(self) -> None:
        test_06_d06_lean4_string_interpolation_splices_audited()

    def test_07_d07_comment_attribute_false_positive_eliminated_case(self) -> None:
        test_07_d07_comment_attribute_false_positive_eliminated()

    def test_08_d08_compiler_trust_unsafe_ffi_and_guillemets_closed_case(self) -> None:
        test_08_d08_compiler_trust_unsafe_ffi_and_guillemets_closed()

    def test_09_d09_sarif_v210_uri_confinement_and_schema_error_contract_case(self) -> None:
        test_09_d09_sarif_v210_uri_confinement_and_schema_error_contract()

    def test_10_d10_twelve_operator_vendi_ebh_and_dyadic_sybil_paradox_case(self) -> None:
        test_10_d10_twelve_operator_vendi_ebh_and_dyadic_sybil_paradox()

    def test_11_d11_asgi3_lifespan_disconnect_and_fastapi_parity_case(self) -> None:
        test_11_d11_asgi3_lifespan_disconnect_and_fastapi_parity()

    def test_12_d12_multiline_distinct_fingerprints_pure_ast_and_kural3_case(self) -> None:
        test_12_d12_multiline_distinct_fingerprints_pure_ast_and_kural3()


if __name__ == "__main__":
    _pg_unittest.main()
