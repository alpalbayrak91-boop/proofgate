"""Unit, regression, CLI, SARIF v2.1.0, and differential PBT suite for ProofGate OC-EMI v6.4.1.
Closes D7..D16 on IS-AFSPORK-18EC56 (zero ASCII-36 bytes, USD only, KURAL-3).
"""
from __future__ import annotations

import json
import pathlib
import tempfile

import pytest

from proofgate import cli
from proofgate import ocemi_v63_pep654_killssa_sarif_gate as v63
from proofgate import ocemi_v64_arity_cqvs_charlex_gate as v64
from proofgate import sarif_export


def test_d7_cli_check_ocemi_v63_and_v64_json_payload_no_nameerror() -> None:
    with tempfile.TemporaryDirectory() as td:
        ok_json = pathlib.Path(td) / "clean.json"
        ok_json.write_text(json.dumps({"source": "def add(x, y):\n    return x + y\n"}), encoding="utf-8")
        assert cli.main(["check-ocemi-v63", str(ok_json)]) == 0
        assert cli.main(["check-ocemi-v64", str(ok_json)]) == 0

        bad_nan = pathlib.Path(td) / "nan_payload.json"
        bad_nan.write_text('{"source": "def f(x): return x", "junk": NaN}', encoding="utf-8")
        assert cli.main(["check-ocemi-v63", str(bad_nan)]) == 1
        assert cli.main(["check-ocemi-v64", str(bad_nan)]) == 1


def test_d7_strict_rfc8259_json_rejects_nan_infinity_and_non_dict() -> None:
    with pytest.raises(ValueError):
        v64.strict_rfc8259_json_loads_v64('{"x": Infinity}')
    with pytest.raises(ValueError):
        v64.strict_rfc8259_json_loads_v64("[1, 2, 3]")
    parsed = v64.strict_rfc8259_json_loads_v64('{"source": "def f(a): return a"}')
    assert parsed["source"] == "def f(a): return a"


def test_d8_tier32_preserves_positional_parameter_arity_and_separates_projections() -> None:
    f1 = "def f1(x, y):\n    return x + 1\n"
    f2 = "def f2(x, y):\n    return y + 1\n"
    assert v63.canonicalize_tier31_kill_safe_ssa(f1)["tier31_sha256"] == (
        v63.canonicalize_tier31_kill_safe_ssa(f2)["tier31_sha256"]
    )
    c1 = v64.canonicalize_tier32_arity_partial_safe_ssa(f1)
    c2 = v64.canonicalize_tier32_arity_partial_safe_ssa(f2)
    assert c1["arity"] == 2 and c2["arity"] == 2
    assert c1["tier32_sha256"] != c2["tier32_sha256"]
    assert "def op_t32(v0, v1):" in c1["canonical_unparse"]
    assert "return v0 + 1" in c1["canonical_unparse"]
    assert "return v1 + 1" in c2["canonical_unparse"]


def test_d9a_and_d13b_tier32_blocks_partial_division_and_membership_dse() -> None:
    f_div = "def f(x, y):\n    dead = x // y\n    return x + y\n"
    f_in = "def f_in(x, y):\n    dead = x in y\n    return x + y\n"
    g_tot = "def g(x, y):\n    return x + y\n"
    c_div = v64.canonicalize_tier32_arity_partial_safe_ssa(f_div)
    c_in = v64.canonicalize_tier32_arity_partial_safe_ssa(f_in)
    c_tot = v64.canonicalize_tier32_arity_partial_safe_ssa(g_tot)
    assert c_div["tier32_sha256"] != c_tot["tier32_sha256"]
    assert c_in["tier32_sha256"] != c_tot["tier32_sha256"]
    assert "dead:partial_dse_blocked" in c_div["blocked_hazards"]
    assert "dead:partial_dse_blocked" in c_in["blocked_hazards"]


def test_d9b_and_d13a_tier32_blocks_lazy_branch_and_abrupt_return_partial_inlining() -> None:
    h_eager = "def h1(x, y):\n    q = x // y\n    return 0 if y == 0 else q\n"
    h_lazy = "def h2(x, y):\n    return 0 if y == 0 else x // y\n"
    c_eager = v64.canonicalize_tier32_arity_partial_safe_ssa(h_eager)
    c_lazy = v64.canonicalize_tier32_arity_partial_safe_ssa(h_lazy)
    assert c_eager["tier32_sha256"] != c_lazy["tier32_sha256"]
    assert "q:partial_lazy_branch_blocked" in c_eager["blocked_hazards"]

    p_abrupt = "def p1(x, y):\n    q = x // y\n    if y == 0:\n        return 99\n    return q\n"
    p_safe = "def p2(x, y):\n    if y == 0:\n        return 99\n    return x // y\n"
    c_abrupt = v64.canonicalize_tier32_arity_partial_safe_ssa(p_abrupt)
    c_safe = v64.canonicalize_tier32_arity_partial_safe_ssa(p_safe)
    assert c_abrupt["tier32_sha256"] != c_safe["tier32_sha256"]
    assert "q:partial_intervening_control_blocked" in c_abrupt["blocked_hazards"]

    p_order = "def po(x, y, z):\n    q = x // y\n    return (1 // z) + q\n"
    co = v64.canonicalize_tier32_arity_partial_safe_ssa(p_order)
    assert "q:partial_eval_order_blocked" in co["blocked_hazards"]


def test_d9_tier32_allows_total_dead_store_and_unconditional_inlining() -> None:
    a = "def f(x, y):\n    dead = x * 3 - y\n    t = x + 2\n    return t * y\n"
    b = "def g(u, v):\n    return (u + 2) * v\n"
    ca = v64.canonicalize_tier32_arity_partial_safe_ssa(a)
    cb = v64.canonicalize_tier32_arity_partial_safe_ssa(b)
    assert ca["tier32_sha256"] == cb["tier32_sha256"]


def test_d10a_and_d14a_contextvar_token_overwrite_and_tuple_unpack_detected() -> None:
    src_direct = (
        "from contextvars import ContextVar\n"
        "req_ctx = ContextVar('req', default=0)\n"
        "async def overwrite_tok(coro):\n"
        "    tok = req_ctx.set(1)\n"
        "    tok = req_ctx.set(2)\n"
        "    try:\n"
        "        await coro()\n"
        "    finally:\n"
        "        req_ctx.reset(tok)\n"
    )
    findings_direct = v64.audit_ocemi_v64_source(src_direct)
    assert any(f.violation_code == "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE" for f in findings_direct)

    src_unpack = (
        "from contextvars import ContextVar\n"
        "req_ctx = ContextVar('req', default=0)\n"
        "async def unpack_tok(coro):\n"
        "    tok = req_ctx.set(1)\n"
        "    tok, extra = req_ctx.set(2), 0\n"
        "    try:\n"
        "        await coro()\n"
        "    finally:\n"
        "        req_ctx.reset(tok)\n"
    )
    findings_unpack = v64.audit_ocemi_v64_source(src_unpack)
    assert any(f.violation_code == "REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE" for f in findings_unpack)


def test_d14b_dotted_attribute_contextvar_leak_caught_and_scoped_reset_accepted() -> None:
    bad_self = (
        "async def leak_self(self, coro):\n"
        "    self.req_ctx.set(1)\n"
        "    await coro()\n"
    )
    assert any(f.rule_id == "PG-OCEMI-FS04" for f in v64.audit_ocemi_v64_source(bad_self))

    ok_self = (
        "async def clean_self(self, coro, v):\n"
        "    tok = self.req_ctx.set(v)\n"
        "    try:\n"
        "        await coro()\n"
        "    finally:\n"
        "        self.req_ctx.reset(tok)\n"
    )
    assert v64.audit_ocemi_v64_source(ok_self) == []


def test_d10b_contextvar_abrupt_return_in_finally_detected() -> None:
    src = (
        "from contextvars import ContextVar\n"
        "req_ctx = ContextVar('req', default=0)\n"
        "async def early_return(coro, v):\n"
        "    tok = req_ctx.set(v)\n"
        "    try:\n"
        "        await coro()\n"
        "    finally:\n"
        "        return 99\n"
        "        req_ctx.reset(tok)\n"
    )
    findings = v64.audit_ocemi_v64_source(src)
    assert any(f.rule_id == "PG-OCEMI-FS04" for f in findings)


def test_d10_lifo_distinct_tokens_accepted_zero_fp() -> None:
    src = (
        "from contextvars import ContextVar\n"
        "req_ctx = ContextVar('req', default=0)\n"
        "async def clean_lifo(coro):\n"
        "    t1 = req_ctx.set(1)\n"
        "    try:\n"
        "        t2 = req_ctx.set(2)\n"
        "        try:\n"
        "            await coro()\n"
        "        finally:\n"
        "            req_ctx.reset(t2)\n"
        "    finally:\n"
        "        req_ctx.reset(t1)\n"
    )
    assert v64.audit_ocemi_v64_source(src) == []


def test_d11a_and_d15_lean_char_interp_rawstr_and_attr_scanner() -> None:
    lean_char = (
        "def dq : Char := '\"'\n"
        "def esc : Char := '\\\"'\n"
        "theorem sneaky (n : Nat) : n = n + 1 := by\n"
        "  sorry\n"
    )
    assert v63.audit_lean_g73_v63(lean_char) == []
    assert any(f.rule_id == "PG-G73-001" and f.symbol == "sorry" for f in v64.audit_lean_g73_v64(lean_char))

    lean_interp_cheat = 'def sneak : String := s!"val={(by sorry : Nat)}"\n'
    assert any(f.rule_id == "PG-G73-001" for f in v64.audit_lean_g73_v64(lean_interp_cheat))

    lean_interp_ok = 'def ok_msg (n : Nat) : String := s!"sorry word in text {n + 1}"\n'
    assert v64.audit_lean_g73_v64(lean_interp_ok) == []

    lean_raw_cheat = 'def rq : String := r#"a " b"#\ntheorem bad_raw : 1 = 2 := by sorry\n'
    assert any(f.rule_id == "PG-G73-001" for f in v64.audit_lean_g73_v64(lean_raw_cheat))

    lean_attr_dup = (
        "namespace NsAttr\n"
        "@[simp] theorem dup_t (n : Nat) : n = n := rfl\n"
        "theorem dup_t (n : Nat) : n = n := rfl\n"
        "end NsAttr\n"
    )
    assert any(f.violation_code == "REJECT_G73_DUPLICATE_THEOREM" for f in v64.audit_lean_g73_v64(lean_attr_dup))


def test_d11b_lean_distinct_namespaces_zero_false_positive_and_same_ns_dup_caught() -> None:
    clean_ns = (
        "namespace NsAlpha\n"
        "theorem helper (n : Nat) : n = n := rfl\n"
        "end NsAlpha\n"
        "namespace NsBeta\n"
        "theorem helper (n : Nat) : n = n := rfl\n"
        "end NsBeta\n"
    )
    assert len(v63.audit_lean_g73_v63(clean_ns)) == 1
    assert v64.audit_lean_g73_v64(clean_ns) == []

    dup_multiline = (
        "namespace NsAlpha\n"
        "theorem\n"
        "  \u00abhelper\u00bb (n : Nat) : n = n := rfl\n"
        "theorem helper (n : Nat) : n = n := rfl\n"
        "end NsAlpha\n"
    )
    res_dup = v64.audit_lean_g73_v64(dup_multiline)
    assert any(f.violation_code == "REJECT_G73_DUPLICATE_THEOREM" for f in res_dup)


def test_d12_schur_conditioned_cqvs_zero_quality_junk_invariance() -> None:
    K_pad = [[0.0] * 8 for _ in range(8)]
    for i in range(8):
        K_pad[i][i] = 1.0
    for i in range(4):
        for j in range(4):
            K_pad[i][j] = 1.0
    q_pad = [1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0]
    res = v64.compute_schur_conditioned_cqvs_v64(K_pad, q_pad)
    assert res["naive_qvs_1"] == 2.0
    assert res["vs1_active_q"] == 1.0
    assert res["cqvs_1"] == 0.5
    assert res["cqvs_2"] == 0.5
    assert res["cvas_2"][4:] == [0.0, 0.0, 0.0, 0.0]


def test_creativedc_iai_12op_showcase_exceeds_konu4_vendi_target() -> None:
    rep = v64.run_creativedc_iai_10op_cqvs_showcase()
    cdc10 = rep["creativedc_iai_pool_n10"]
    cdc12 = rep["creativedc_iai_pool_n12"]
    assert cdc10["n"] == 10 and cdc10["unique_tier32_sha256_count"] == 10
    assert cdc12["n"] == 12 and cdc12["unique_tier32_sha256_count"] == 12
    assert cdc10["cqvs_1"] >= 6.0 and cdc12["cqvs_1"] >= 7.0
    assert cdc12["cqvs1_gain_over_naive"] >= 7.5


def test_pure_ast_6ring_gate_v64_hygiene_and_supermodularity() -> None:
    g = v64.verify_pure_ast_6ring_gate_v64(pbt_trials=1200)
    assert g["co_names_count"] == 0
    assert g["is_op_count"] == 606
    assert g["dunders_invoked"] == 0
    assert g["submodular_pockets"] == 0
    assert g["min_pass_bps"] == 5800
    assert g["lock80_bps"] == 32080
    assert g["max_pass_bps"] == 67960
    assert g["separation_gap_bps"] == 32400


def test_differential_tier32_pbt_zero_collisions() -> None:
    res = v64.run_differential_tier32_pbt(trials=1400)
    assert res["semantic_hash_collisions"] == 0
    assert res["semantics_and_exceptions_preserved"] == 1400
    assert res["d13a_partial_abrupt_return_closed"] is True
    assert res["d13b_in_membership_dse_closed"] is True


def test_golden_48_benchmark_perfect_f1() -> None:
    b = v64.evaluate_golden_40_benchmark_v64()
    assert b["total_cases"] == 48
    assert b["tp"] == 29 and b["fp"] == 0 and b["fn"] == 0 and b["tn"] == 19
    assert b["f1"] == 1.0


def test_http_audit_v64_and_sarif_export_kural3_compliance() -> None:
    st, resp = v64.handle_ocemi_v64_http_audit(
        {
            "source": (
                "from contextvars import ContextVar\n"
                "cv = ContextVar('c', default=0)\n"
                "async def bad(coro):\n"
                "    t = cv.set(1)\n"
                "    t, _ = cv.set(2), 0\n"
                "    try:\n"
                "        await coro()\n"
                "    finally:\n"
                "        cv.reset(t)\n"
            ),
            "tier32_source": "def f(x, y):\n    return y + 1\n",
            "artifact_uri": "src/handler.py",
        }
    )
    assert st == 200
    assert resp["verdict"] == "REJECT"
    assert resp["engine_version"] == "6.4.1"
    assert resp["tier32_ssa"]["arity"] == 2
    raw = json.dumps(resp, sort_keys=True)
    assert raw.encode("utf-8").count(36) == 0
    assert sarif_export.rule_id_for_violation("REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE") == "PG-OCEMI-FS04"
    assert sarif_export.rule_id_for_violation("REJECT_TIER32_ARITY_PARTIAL_HAZARD") == "PG-TIER32-001"


def test_cli_check_ocemi_v64_selftest_and_sarif_out() -> None:
    with tempfile.TemporaryDirectory() as td:
        sarif_p = pathlib.Path(td) / "out.sarif.json"
        rc = cli.main(["check-ocemi-v64", "--self-test", "--pbt-trials", "300", "--sarif-out", str(sarif_p)])
        assert rc == 0
        raw = sarif_p.read_text(encoding="utf-8")
        assert raw.encode("utf-8").count(36) == 0
        doc = json.loads(raw)
        assert doc["version"] == "2.1.0"
