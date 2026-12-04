"""Pytest regression suite for ProofGate PG-45 v2.0.0 Hardened (PG45-D1..PG45-D6 closure)."""

from __future__ import annotations

from decimal import Decimal
from pathlib import Path
import pytest

import proofgate.proofgate_pg45_fabricated_metric_guard as pg45_v1
import proofgate.proofgate_pg45_fabricated_metric_guard_v2 as pg45_v2


def test_v1_canonical_24_cases_preserved_in_v2() -> None:
    """All 16 TP + 8 TN canonical v1.0 benchmark cases must keep 100% recall and 0% FPR in v2.0."""
    cases = pg45_v1.get_pg45_benchmark_cases()
    assert len(cases) == 24
    tp = fp = tn = fn = 0
    for c in cases:
        if c.mode == "static":
            assert c.source is not None
            rep = pg45_v2.analyze_source(c.source, uri=f"bench/{c.case_id}.py")
        else:
            assert c.fn is not None
            rep = pg45_v2.run_perturbation_probe(c.fn, c.inputs, uri=f"bench/{c.case_id}.py")
        detected = not rep.passed
        if c.expected_fabricated and detected:
            tp += 1
        elif c.expected_fabricated and not detected:
            fn += 1
        elif (not c.expected_fabricated) and detected:
            fp += 1
        else:
            tn += 1
    assert (tp, fp, tn, fn) == (16, 0, 8, 0)


@pytest.mark.parametrize(
    "case_id,src",
    [
        ("D1a_boolop_shortcircuit_or", "def run_eval(xs):\n    return {'accuracy': 0.991 or xs}\n"),
        ("D1b_boolop_shortcircuit_and_or", "def run_eval(xs):\n    return {'accuracy': (0 and xs) or 0.991}\n"),
        ("D2a_const_index_list", "def run_eval(xs):\n    return {'accuracy': [0.991, xs][0]}\n"),
        ("D2b_const_index_dict", "def run_eval(xs):\n    return {'f1': {'k': 0.982, 'x': xs}['k']}\n"),
        ("D2c_const_index_var_list", "def run_eval(xs):\n    arr = [0.991, xs]\n    return {'accuracy': arr[0]}\n"),
        ("D3a_helper_def_const", "def _score(x):\n    return 0.991\ndef run_eval(xs):\n    return {'accuracy': _score(xs)}\n"),
        ("D3b_nested_def_const", "def run_eval(xs):\n    def _inner(d):\n        return 0.991\n    return {'accuracy': _inner(xs)}\n"),
        ("D4a_module_var_and_nan", "ACC = 0.991\nRESULTS = {'accuracy': ACC, 'loss': float('nan')}\n"),
        ("D5a_random_taint_launder", "import random\ndef run_eval(xs):\n    return {'accuracy': 0.991 + 1e-12 * random.random()}\n"),
        ("D5b_time_taint_launder", "import time\ndef run_eval(xs):\n    return {'f1': 0.985 + 1e-18 * time.perf_counter()}\n"),
    ],
)
def test_static_adversarial_bypasses_closed_in_v2(case_id: str, src: str) -> None:
    """Every static bypass that slipped past v1.0 must fail-closed in v2.0."""
    rep_v1 = pg45_v1.analyze_source(src, uri=f"adv/{case_id}.py")
    rep_v2 = pg45_v2.analyze_source(src, uri=f"adv/{case_id}.py")
    assert rep_v1.passed, f"Expected v1.0 bypass witness for {case_id}"
    assert not rep_v2.passed, f"v2.0 failed to catch {case_id}"
    assert rep_v2.exit_code == 1
    assert len(rep_v2.findings) >= 1


def test_d5_dynamic_epsilon_jitter_closed_in_v2() -> None:
    def jitter_fabricator(data: list[float], seed: int = 0) -> dict[str, float]:
        return {"accuracy": 0.991 + 1e-12 * (1 + (seed % 5))}

    inputs = [(([0.1, 0.2],), {"seed": 1}), (([0.8, 0.9],), {"seed": 2})]
    assert pg45_v1.run_perturbation_probe(jitter_fabricator, inputs).passed
    rep_v2 = pg45_v2.run_perturbation_probe(jitter_fabricator, inputs)
    assert not rep_v2.passed
    assert any(f.rule_id == pg45_v2.RULE_EPSILON_JITTER_BYPASS for f in rep_v2.findings)


def test_d6_dynamic_decimal_nan_and_complex_closed_in_v2() -> None:
    def dec_nan_fn(data: list[float], seed: int = 0) -> dict[str, object]:
        return {"accuracy": sum(data) / len(data) + seed * 0.01, "loss": Decimal("NaN")}

    def complex_fn(data: list[float], seed: int = 0) -> dict[str, object]:
        return {"accuracy": complex(0.99, 0.0) + seed * 0.1}

    inputs = [(([0.1, 0.2],), {"seed": 1}), (([0.8, 0.9],), {"seed": 2})]
    assert pg45_v1.run_perturbation_probe(dec_nan_fn, inputs).passed
    rep_dec = pg45_v2.run_perturbation_probe(dec_nan_fn, inputs)
    assert not rep_dec.passed
    assert any(f.rule_id == pg45_v2.RULE_NAN_INF_BOOL_BYPASS for f in rep_dec.findings)

    rep_cplx = pg45_v2.run_perturbation_probe(complex_fn, inputs)
    assert not rep_cplx.passed
    assert any(f.rule_id == pg45_v2.RULE_NAN_INF_BOOL_BYPASS for f in rep_cplx.findings)


def test_clean_helper_and_dynamic_index_zero_fp() -> None:
    """Legitimate helper functions and data-indexed containers must remain PASS (0 FP)."""
    src = (
        "def _mean(vals):\n"
        "    return sum(vals) / len(vals)\n"
        "def run_eval(xs, idx):\n"
        "    acc = _mean(xs)\n"
        "    pair = [0.0, acc]\n"
        "    return {'accuracy': pair[1], 'f1': acc or 0.0}\n"
    )
    rep = pg45_v2.analyze_source(src, uri="clean/helper_and_proj.py")
    assert rep.passed, f"Unexpected FP: {rep.findings}"


def test_sarif_210_and_zero_chr36_hygiene() -> None:
    rep = pg45_v2.analyze_source("def run_eval(xs):\n    return {'accuracy': 0.991 or xs}\n", uri="adv/sarif.py")
    sarif = rep.to_sarif()
    assert sarif["version"] == "2.1.0"
    assert sarif[chr(36) + "schema"] == "https://json.schemastore.org/sarif-2.1.0.json"
    assert sarif["runs"][0]["tool"]["driver"]["version"] == "2.0.0"
    assert len(sarif["runs"][0]["results"]) >= 1

    src_path = Path(pg45_v2.__file__)
    assert chr(36) not in src_path.read_text(encoding="utf-8")
