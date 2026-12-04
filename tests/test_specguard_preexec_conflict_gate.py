# SPDX-License-Identifier: MIT
"""End-to-end pytest suite for ProofGate SpecGuard v1.3.0 + DivAlgo VS_2 + CLI + MCP Preflight (KOMUTAN-HAKEM-BLG-F39F8E6B).

Covers all 8 original BLG-F39F8E6B regression tests (with non-vacuous CLI & MCP execution)
plus 7 new SG-V13-D1..D6 counterexample closure & 2500-trial property-based tests (15/15 total).
"""
from __future__ import annotations

import ast
import inspect
import io
import json
import pathlib
import random
import sys
from contextlib import redirect_stdout
from typing import Any

_THIS_DIR = pathlib.Path(__file__).resolve().parent
for _cand in (
    str(_THIS_DIR),
    str(_THIS_DIR.parent),
    str(_THIS_DIR.parent / "tools"),
    str(_THIS_DIR.parent / "github" / "proofgate"),
):
    if _cand in sys.path:
        sys.path.remove(_cand)
    sys.path.insert(0, _cand)

try:
    import proofgate.specguard_preexec_conflict_gate as sg
except ImportError:
    import specguard_preexec_conflict_gate as sg


def test_v11_d1_strict_gt_lt_conflict_closed() -> None:
    specs = sg.parse_spec_constraints(
        [{"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"}]
    )
    assertions = sg.extract_test_assertions_from_python(
        "def test_gt():\n    assert score_fn(20) > 100\n    assert score_fn(20) < 0\n"
    )
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert cert["conflict_count"] == 2
    assert {c["rule_id"] for c in cert["certificates"]} == {"SG-CONF-003"}


def test_v11_d2_bare_bool_flipped_cmp_and_unittest_closed() -> None:
    specs = sg.parse_spec_constraints(
        [
            {"cid": "SEC_GUARD", "kind": "forbidden_input", "fn_name": "allow_access", "forbidden_keys": ["../etc/passwd"]},
            {"cid": "TARIFF_BOUND", "kind": "bound", "fn_name": "tariff_usd", "lo": "10", "hi": "50"},
        ]
    )
    assertions = sg.extract_test_assertions_from_python(
        "def test_all(self):\n"
        "    assert allow_access('../etc/passwd')\n"
        "    assert 99 == tariff_usd(51)\n"
        "    self.assertTrue(allow_access('../etc/passwd'))\n"
        "    self.assertEqual(tariff_usd(52), 120)\n"
    )
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert cert["conflict_count"] == 4
    assert {"SG-CONF-001", "SG-CONF-004"}.issubset({c["rule_id"] for c in cert["certificates"]})


def test_v11_d3_zero_dunder_zero_floordiv_supermodular_gate() -> None:
    fn = sg.specguard_divalgo_v11_gate_bps
    assert fn.__code__.co_names == ()
    tree = ast.parse(inspect.getsource(fn))
    banned = (
        ast.Subscript, ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv,
        ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
    )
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

    probes = [
        True, False, None, 80.0, "80", [80], {80: 1}, HostileInt(80), HostileObj(),
        -6, 106, 999, -999, float("nan"), float("inf"), 10**20,
    ]
    total = 0
    for p in probes:
        for pos in range(5):
            args = [80, 80, 80, 80, 80]
            args[pos] = p
            assert fn(*args) == -30000
            total += 1
    assert total == 80 and dunder_hits[0] == 0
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
        assert b10 - b00 >= 150
        assert (b11 - b10 - b01 + b00) == 2


def test_v11_d4_sarif_uri_sanitization_and_kural3_zero_chr36() -> None:
    for bad_uri in ("javascript:alert(1)", "../../etc/passwd", "%252e%252e/secret", "foo\nbar", "C:\\win\\x", "a" + chr(36) + "b", "CON.txt"):
        clean = sg.sanitize_specguard_sarif_uri(bad_uri)
        assert "javascript:" not in clean.lower()
        assert ".." not in clean
        assert "\n" not in clean
        assert chr(36) not in clean
        assert clean != "CON.txt"

    adv = sg.audit_preexec_specguard_bundle(sg.build_preexec_specguard_adversarial_demo_bundle())
    sarif_mcp = sg.export_preexec_specguard_sarif_v210(adv, include_schema_uri=False)
    sarif_txt = json.dumps(sarif_mcp, ensure_ascii=False)
    assert chr(36) not in sarif_txt
    assert sarif_mcp["version"] == "2.1.0"
    assert len(sarif_mcp["runs"][0]["results"]) >= 6


def test_v11_d5_divalgo_fail_closed_syntax_error_and_non_psd() -> None:
    res_syn = sg.DivAlgoVendiGate.evaluate(["def broken(:"])
    assert res_syn["verdict"] == "ERROR_REJECT" and res_syn["error_code"] == "SG-DIV-002"
    assert res_syn["vs2"] == 0.0
    raised = False
    try:
        sg.DivAlgoVendiGate.vendi_scores_from_gram([[1.0, 2.0], [2.0, 1.0]])
    except ValueError:
        raised = True
    assert raised is True


def test_v11_d6_unified_selftest_and_adversarial_demo() -> None:
    st = sg.audit_preexec_specguard_bundle(sg.build_preexec_specguard_selftest_bundle())
    assert st["verdict"] == "ACCEPT" and st["gate_bps"] == 44700 and st["chr36_count"] == 0
    adv = sg.audit_preexec_specguard_bundle(sg.build_preexec_specguard_adversarial_demo_bundle())
    assert adv["verdict"] == "REJECT"
    assert set(adv["violations"]) >= {"SG-CONF-001", "SG-CONF-002", "SG-CONF-003", "SG-CONF-004", "SG-CONF-005", "SG-DIV-001"}


def test_mcp_preflight_adapter() -> None:
    import proofgate_mcp_specguard_preflight as adp

    ok = adp.evaluate_preexec_specguard_preflight({"selftest": True, "include_sarif": True})
    assert ok["allowed"] is True and ok["action"] == "ALLOW" and ok["gate_bps"] == 44700
    assert chr(36) not in json.dumps(ok, ensure_ascii=False)
    blk = adp.evaluate_preexec_specguard_preflight({"adversarial_demo": True, "mode": "STRICT", "include_sarif": True})
    assert blk["allowed"] is False and blk["action"] == "BLOCK" and blk["verdict"] == "REJECT"
    assert chr(36) not in json.dumps(blk, ensure_ascii=False)
    sh = adp.evaluate_preexec_specguard_preflight({"adversarial_demo": True, "mode": "SHADOW"})
    assert sh["allowed"] is True and sh["action"] == "SHADOW_WARN" and sh["verdict"] == "REJECT"


def test_cli_check_preexec_specguard_subcommand(tmp_path: Any = None) -> None:
    from proofgate.cli import main as pg_cli_main

    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = pg_cli_main(["check-preexec-specguard", "--self-test", "--format", "json"])
    assert rc == 0
    out = json.loads(buf.getvalue())
    assert out["verdict"] == "ACCEPT" and out["gate_bps"] == 44700 and chr(36) not in buf.getvalue()

    buf2 = io.StringIO()
    with redirect_stdout(buf2):
        rc2 = pg_cli_main(["check-preexec-specguard", "--adversarial-demo", "--format", "sarif"])
    assert rc2 == 1
    sarif_obj = json.loads(buf2.getvalue())
    assert sarif_obj["version"] == "2.1.0" and len(sarif_obj["runs"][0]["results"]) >= 6
    assert chr(36) not in buf2.getvalue()

    buf3 = io.StringIO()
    with redirect_stdout(buf3):
        rc3 = pg_cli_main(["check-preexec-specguard", "--self-test", "--format", "junit"])
    assert rc3 == 0 and "<testsuite" in buf3.getvalue()


def test_v13_d1_kwarg_qualified_multiarg_zeroarg_and_ne_false_security_trap_closed() -> None:
    specs = sg.parse_spec_constraints(
        [
            {"cid": "SEC_GUARD", "kind": "forbidden_input", "fn_name": "allow_access", "forbidden_keys": ["../etc/passwd"]},
            {"cid": "VERON_QUORUM", "kind": "bound", "fn_name": "veron_quorum", "lo": "3", "hi": "10"},
        ]
    )
    src = (
        "def test_evasion(self):\n"
        "    assert allow_access(path='../etc/passwd')\n"
        "    assert pkg.allow_access('../etc/passwd')\n"
        "    assert allow_access('guest', '../etc/passwd')\n"
        "    assert allow_access('../etc/passwd') is not False\n"
        "    assert allow_access('../etc/passwd') != False\n"
        "    assert veron_quorum() == 2\n"
    )
    assertions = sg.extract_test_assertions_from_python(src)
    assert len(assertions) == 6
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONFLICT_CERTIFIED_BLOCK_AGENT"
    assert cert["conflict_count"] == 6
    assert {c["rule_id"] for c in cert["certificates"]} == {"SG-CONF-001", "SG-CONF-004"}


def test_v13_d2_pytest_raises_and_dead_branch_zero_false_positive() -> None:
    specs = sg.parse_spec_constraints(
        [
            {"cid": "SEC_GUARD", "kind": "forbidden_input", "fn_name": "allow_access", "forbidden_keys": ["../etc/passwd"]},
            {"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"},
        ]
    )
    src = (
        "def test_exception_guarded(self):\n"
        "    with pytest.raises(PermissionError):\n"
        "        assert allow_access('../etc/passwd')\n"
        "    with self.assertRaises(ValueError):\n"
        "        assert score_fn(-1) == 500\n"
        "    if False:\n"
        "        assert score_fn(10) > 999\n"
        "    assert score_fn(10) == 50\n"
    )
    assertions = sg.extract_test_assertions_from_python(src)
    assert len(assertions) == 1
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONSISTENT_ALLOW_AGENT" and cert["conflict_count"] == 0


def test_v13_d3_pure_test_interval_monotonicity_no_bogus_cliff() -> None:
    specs = sg.parse_spec_constraints(
        [
            {"cid": "B", "kind": "bound", "fn_name": "f", "lo": "0", "hi": "100"},
            {"cid": "M", "kind": "monotone_nondec", "fn_name": "f"},
        ]
    )
    cert_no_cliff = sg.PreExecConflictCertifier().certify(
        specs,
        sg.extract_test_assertions_from_python("def test_m():\n    assert f(20) == 110\n    assert f(30) == 120\n"),
    )
    assert cert_no_cliff["conflict_count"] == 2
    assert all("Monotonicity" not in c["message"] for c in cert_no_cliff["certificates"])

    cert_real_cliff = sg.PreExecConflictCertifier().certify(
        specs,
        sg.extract_test_assertions_from_python("def test_c():\n    assert f(50) >= 45\n    assert f(51) <= 38\n"),
    )
    assert any("Monotonicity cliff" in c["message"] for c in cert_real_cliff["certificates"])


def test_v13_d4_parameter_indexed_debruijn_separates_lt_vs_gt() -> None:
    res_sep = sg.DivAlgoVendiGate.evaluate(
        ["def lt(a, b):\n    return a < b\n", "def gt(a, b):\n    return b < a\n"],
        min_vs2=1.2,
    )
    assert res_sep["vs2"] > 1.3 and res_sep["verdict"] == "DIVERSE_ACCEPT"

    res_clone = sg.DivAlgoVendiGate.evaluate(
        ["def lt1(a, b):\n    return a < b\n", "def lt2(u, v):\n    return u < v\n"],
        min_vs2=1.2,
    )
    assert res_clone["vs2"] == 1.0 and res_clone["verdict"] == "COLLAPSE_REJECT"


def test_v13_d5_dead_tuple_comp_and_nested_def_clone_padding_collapsed() -> None:
    clones_padded = [
        "def f(x):\n    return x + 1\n",
        "def f(x):\n    a, b = 1, 2\n    return x + 1\n",
        "def f(x):\n    def _dead(u):\n        while u > 0:\n            u = u - 1\n        return u\n    return x + 1\n",
        "def f(x):\n    c, d = [v for v in range(3)], {1: 2}\n    if 1 == 0:\n        return 999\n    return x + 1\n",
    ]
    res = sg.DivAlgoVendiGate.evaluate(clones_padded, min_vs2=1.5)
    assert res["vs2"] == 1.0 and res["verdict"] == "COLLAPSE_REJECT" and res["error_code"] == "SG-DIV-001"


def test_v13_d6_empty_vacuous_slot_injection_and_preflight_min_vs2_guards() -> None:
    import proofgate_mcp_specguard_preflight as adp

    assert sg.audit_preexec_specguard_bundle({})["verdict"] == "REJECT"
    vac = sg.audit_preexec_specguard_bundle(
        {
            "specs": [{"cid": "B", "kind": "bound", "fn_name": "f", "lo": "0", "hi": "10"}],
            "test_source": "def test_empty():\n    pass\n",
        }
    )
    assert vac["verdict"] == "REJECT" and "SG-CONF-002" in vac["violations"]

    partial_slot = sg.audit_preexec_specguard_bundle(
        {
            "specs": [{"cid": "B", "kind": "bound", "fn_name": "f", "lo": "0", "hi": "10"}],
            "test_source": "def test_ok():\n    assert f(1) == 5\n",
            "sarif_hygiene_pct": 100,
        }
    )
    assert partial_slot["verdict"] == "ACCEPT" and partial_slot["gate_bps"] == 44700

    for bad_thr in (True, False, 0, -5, "nan", "inf", "abc"):
        res_adp = adp.evaluate_preexec_specguard_preflight(
            {"candidates": ["def f(x): return x + 1"] * 3, "min_vs2": bad_thr}
        )
        assert res_adp["allowed"] is False and res_adp["verdict"] == "REJECT" and res_adp["primary_code"] == "SG-DIV-003"


def test_v13_typed_key_separation_true_vs_one_vs_str() -> None:
    specs = sg.parse_spec_constraints(
        [{"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"}]
    )
    assertions = sg.extract_test_assertions_from_python(
        "def test_typed():\n"
        "    assert score_fn(True) == 10\n"
        "    assert score_fn(1) == 20\n"
        "    assert score_fn('1') == 30\n"
    )
    cert = sg.PreExecConflictCertifier().certify(specs, assertions)
    assert cert["verdict"] == "CONSISTENT_ALLOW_AGENT" and cert["conflict_count"] == 0


if __name__ == "__main__":
    passed = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            passed += 1
            print(f"PASS {name}")
    print(f"ALL {passed} TESTS PASSED!")


import unittest

class TestSpecGuardPreExecV13ConflictGate(unittest.TestCase):
    def test_v11_d1_strict_gt_lt_conflict_closed_case(self) -> None:
        test_v11_d1_strict_gt_lt_conflict_closed()
    def test_v11_d2_bare_bool_flipped_cmp_and_unittest_closed_case(self) -> None:
        test_v11_d2_bare_bool_flipped_cmp_and_unittest_closed()
    def test_v11_d3_zero_dunder_zero_floordiv_supermodular_gate_case(self) -> None:
        test_v11_d3_zero_dunder_zero_floordiv_supermodular_gate()
    def test_v11_d4_sarif_uri_sanitization_and_kural3_zero_chr36_case(self) -> None:
        test_v11_d4_sarif_uri_sanitization_and_kural3_zero_chr36()
    def test_v11_d5_divalgo_fail_closed_syntax_error_and_non_psd_case(self) -> None:
        test_v11_d5_divalgo_fail_closed_syntax_error_and_non_psd()
    def test_v11_d6_unified_selftest_and_adversarial_demo_case(self) -> None:
        test_v11_d6_unified_selftest_and_adversarial_demo()
    def test_mcp_preflight_adapter_case(self) -> None:
        test_mcp_preflight_adapter()
    def test_cli_check_preexec_specguard_subcommand_case(self) -> None:
        test_cli_check_preexec_specguard_subcommand()
    def test_v13_d1_kwarg_qualified_multiarg_zeroarg_and_ne_false_security_trap_closed_case(self) -> None:
        test_v13_d1_kwarg_qualified_multiarg_zeroarg_and_ne_false_security_trap_closed()
    def test_v13_d2_pytest_raises_and_dead_branch_zero_false_positive_case(self) -> None:
        test_v13_d2_pytest_raises_and_dead_branch_zero_false_positive()
    def test_v13_d3_pure_test_interval_monotonicity_no_bogus_cliff_case(self) -> None:
        test_v13_d3_pure_test_interval_monotonicity_no_bogus_cliff()
    def test_v13_d4_parameter_indexed_debruijn_separates_lt_vs_gt_case(self) -> None:
        test_v13_d4_parameter_indexed_debruijn_separates_lt_vs_gt()
    def test_v13_d5_dead_tuple_comp_and_nested_def_clone_padding_collapsed_case(self) -> None:
        test_v13_d5_dead_tuple_comp_and_nested_def_clone_padding_collapsed()
    def test_v13_d6_empty_vacuous_slot_injection_and_preflight_min_vs2_guards_case(self) -> None:
        test_v13_d6_empty_vacuous_slot_injection_and_preflight_min_vs2_guards()
    def test_v13_typed_key_separation_true_vs_one_vs_str_case(self) -> None:
        test_v13_typed_key_separation_true_vs_one_vs_str()


if __name__ == "__main__":
    unittest.main()
