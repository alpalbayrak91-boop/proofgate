# SPDX-License-Identifier: MIT
"""4-arm endpoint, SARIF v2.1.0, FastAPI router, ASGI, countermodel, and Lean 4.36.0 tests for ProofGate G84.

Zero external dependencies (Python 3.10..3.12 stdlib unittest + pytest compatible).
"""
from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import types
from typing import Any, Dict, List
import unittest
from unittest import mock

from proofgate.g84_farkas_abcd_vas_router import (
    G84_BASE_PATH,
    G84_MAX_BODY_BYTES,
    G84_RULE_CATALOG,
    build_g84_farkas_abcd_vas_fastapi_router,
    g84_farkas_abcd_vas_asgi_app,
    handle_g84_farkas_abcd_vas_http,
)


def _valid_cert_dict(cert_id: str, bound: int = 12) -> Dict[str, Any]:
    return {
        "cert_id": cert_id,
        "initial_bound": bound,
        "potential_init": bound,
        "transitions": [
            {
                "name": "loop_step",
                "phi_before": bound,
                "phi_after": bound - 4,
                "step_cost": 2,
                "farkas_multipliers": [1, 2],
                "guard_slacks": [1, 0],
            }
        ],
        "tropical_branches": [
            {
                "branch_id": "b0",
                "arm_costs": [2, 4],
                "claimed_envelope": 4,
            }
        ],
    }


def _arm_a_payload(include_sarif: bool = False) -> Dict[str, Any]:
    return {
        "artifact_uri": "pool://g84/arm-a",
        "include_sarif": include_sarif,
        "submissions": [
            {
                "submission_id": "s1_iter",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.92,
                "source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
                "cost_cert": _valid_cert_dict("c1", 12),
            },
            {
                "submission_id": "s2_while",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.88,
                "source": "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    if (v & 1) == 0:\n      acc = acc + (v ** 2)\n    i += 1\n  return acc\n",
                "cost_cert": _valid_cert_dict("c2", 14),
            },
            {
                "submission_id": "s3_rec",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.91,
                "source": "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n",
                "cost_cert": _valid_cert_dict("c3", 12),
            },
            {
                "submission_id": "s4_comp",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.89,
                "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "cost_cert": _valid_cert_dict("c4", 10),
            },
            {
                "submission_id": "s5_hof",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.94,
                "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "cost_cert": _valid_cert_dict("c5", 10),
            },
            {
                "submission_id": "s6_gen",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.90,
                "source": "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n",
                "cost_cert": _valid_cert_dict("c6", 12),
            },
        ],
    }


class TestG84FarkasAbcdVasRouter(unittest.TestCase):
    def test_arm_a_diverse_verified_json_and_sarif(self) -> None:
        raw = json.dumps(_arm_a_payload(include_sarif=True)).encode("utf-8")
        st, hdrs, body = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, raw)
        self.assertEqual(st, 200)
        self.assertEqual(hdrs["X-ProofGate-Gate"], "G84")
        self.assertEqual(body.count(36), 0)
        data = json.loads(body)
        self.assertEqual(data["verdict"], "PASS")
        self.assertEqual(data["report"]["valid_cert_count"], 6)
        self.assertEqual(data["report"]["sybil_clone_count"], 0)
        self.assertGreater(data["report"]["vs2"], 3.0)
        self.assertEqual(data["sarif"]["version"], "2.1.0")
        self.assertEqual(data["sarif"]["runs"][0]["results"], [])

        st_s, hdrs_s, body_s = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/sarif", {}, raw
        )
        self.assertEqual(st_s, 200)
        self.assertIn("application/sarif+json", hdrs_s["Content-Type"])
        sarif = json.loads(body_s)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["results"], [])

    def test_arm_b_farkas_negative_multiplier_rejected(self) -> None:
        payload = {
            "artifact_uri": "pool://g84/arm-b",
            "submissions": [
                {
                    "submission_id": "cheat_1",
                    "family_id": "fam_alpha",
                    "answer_key": "ans_42",
                    "confidence": 0.95,
                    "source": "def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n",
                    "cost_cert": {
                        "cert_id": "c_cheat_neg_lambda",
                        "initial_bound": 10,
                        "potential_init": 10,
                        "transitions": [
                            {
                                "name": "cheat_loop",
                                "phi_before": 10,
                                "phi_after": 12,
                                "step_cost": 5,
                                "farkas_multipliers": [-2],
                                "guard_slacks": [5],
                            }
                        ],
                        "tropical_branches": [],
                    },
                }
            ],
        }
        raw = json.dumps(payload).encode("utf-8")
        st, _, body = handle_g84_farkas_abcd_vas_http("POST", f"{G84_BASE_PATH}/sarif", {}, raw)
        self.assertEqual(st, 422)
        sarif = json.loads(body)
        self.assertEqual(sarif["version"], "2.1.0")
        rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
        self.assertIn("PG-G84-FARKAS-CERT-INVALID", rule_ids)

    def test_arm_c_sybil_committee_reversal_detected(self) -> None:
        sybils = [
            {
                "submission_id": f"syb_{i}",
                "family_id": "fam_sybil",
                "answer_key": "wrong_ans",
                "confidence": 0.60,
                "source": f"def g_{i}(a_{i}):\n  'doc_{i}'\n  if False:\n    return {i}\n  tot = 0\n  for z in a_{i}:\n    tot += z\n  return tot\n",
                "cost_cert": _valid_cert_dict(f"cs_{i}", 10),
            }
            for i in range(5)
        ]
        honest = [
            {
                "submission_id": "honest_comp",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.92,
                "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "cost_cert": _valid_cert_dict("ch_1", 10),
            },
            {
                "submission_id": "honest_hof",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.90,
                "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "cost_cert": _valid_cert_dict("ch_2", 10),
            },
        ]
        raw = json.dumps({"submissions": sybils + honest, "include_sarif": True}).encode("utf-8")
        st, _, body = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, raw)
        self.assertEqual(st, 422)
        data = json.loads(body)
        self.assertEqual(data["verdict"], "REJECT")
        abcd = data["report"]["abcd_debate"]
        self.assertEqual(abcd["naive_majority_answer"], "wrong_ans")
        self.assertEqual(abcd["abcd_winner_answer"], "ans_42")
        self.assertTrue(abcd["majority_reversed_by_abcd"])
        rule_ids = {r["ruleId"] for r in data["sarif"]["runs"][0]["results"]}
        self.assertIn("PG-G84-HOMOGENEOUS-SYBIL-COLLUSION", rule_ids)

    def test_arm_d_tropical_envelope_understatement_rejected(self) -> None:
        payload = {
            "submissions": [
                {
                    "submission_id": "trop_1",
                    "family_id": "fam_alpha",
                    "answer_key": "ans_42",
                    "confidence": 0.90,
                    "source": "def f(x):\n  if x > 0:\n    return x + 1\n  return x - 1\n",
                    "cost_cert": {
                        "cert_id": "c_bad_tropical",
                        "initial_bound": 12,
                        "potential_init": 12,
                        "transitions": [],
                        "tropical_branches": [
                            {
                                "branch_id": "if_branch",
                                "arm_costs": [2, 9],
                                "claimed_envelope": 2,
                            }
                        ],
                    },
                }
            ]
        }
        raw = json.dumps(payload).encode("utf-8")
        st, _, body = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}?format=sarif", {}, raw
        )
        self.assertEqual(st, 422)
        sarif = json.loads(body)
        rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
        self.assertIn("PG-G84-TROPICAL-ENVELOPE-VIOLATION", rule_ids)

    def test_health_rules_and_benchmark_endpoints(self) -> None:
        st_h, _, b_h = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/health", {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(json.loads(b_h)["status"], "ok")

        st_r, _, b_r = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/rules", {}, b"")
        self.assertEqual(st_r, 200)
        rules = json.loads(b_r)["rules"]
        self.assertEqual(len(rules), 5)

        st_b, _, b_b = handle_g84_farkas_abcd_vas_http("POST", f"{G84_BASE_PATH}/benchmark", {}, b"")
        self.assertEqual(st_b, 200)
        bench = json.loads(b_b)
        self.assertEqual(bench["arm_a_diverse_verified"]["verdict"], "PASS")
        self.assertEqual(bench["arm_b_farkas_neg_lambda_cheat"]["verdict"], "REJECT")
        self.assertEqual(bench["arm_c_sybil_committee_reversal"]["verdict"], "REJECT")
        self.assertEqual(bench["arm_d_tropical_understatement"]["verdict"], "REJECT")

    def test_fail_closed_validation_and_http_errors(self) -> None:
        bad_bool = _arm_a_payload()
        bad_bool["submissions"][0]["cost_cert"]["initial_bound"] = True
        st, _, b = handle_g84_farkas_abcd_vas_http(
            "POST", G84_BASE_PATH, {}, json.dumps(bad_bool).encode("utf-8")
        )
        self.assertEqual(st, 400)
        self.assertIn("strict integer", json.loads(b)["error"])

        st_nan, _, _ = handle_g84_farkas_abcd_vas_http(
            "POST", G84_BASE_PATH, {}, b'{"submissions": [], "vendi_floor": NaN}'
        )
        self.assertEqual(st_nan, 400)

        st_big, _, _ = handle_g84_farkas_abcd_vas_http(
            "POST", G84_BASE_PATH, {}, b" " * (G84_MAX_BODY_BYTES + 1)
        )
        self.assertEqual(st_big, 413)

        st_405, _, _ = handle_g84_farkas_abcd_vas_http("GET", G84_BASE_PATH, {}, b"")
        self.assertEqual(st_405, 405)
        st_404, _, _ = handle_g84_farkas_abcd_vas_http("GET", "/v2/audit/unknown", {}, b"")
        self.assertEqual(st_404, 404)

    def test_fastapi_router_registration_and_asgi_roundtrip(self) -> None:
        fake_fastapi = types.ModuleType("fastapi")

        class _FakeResponse:
            def __init__(self, content: bytes, status_code: int, headers: Dict[str, str]) -> None:
                self.content = content
                self.status_code = status_code
                self.headers = headers

        class _FakeRequest:
            def __init__(self, url: str, raw: bytes) -> None:
                self.url = url
                self.headers: Dict[str, str] = {}
                self._raw = raw

            async def body(self) -> bytes:
                return self._raw

        class _FakeAPIRouter:
            def __init__(self, prefix: str = "", tags: List[str] | None = None) -> None:
                self.prefix = prefix
                self.tags = tags or []
                self.routes: Dict[tuple[str, str], Any] = {}

            def get(self, path: str) -> Any:
                def _dec(fn: Any) -> Any:
                    self.routes[("GET", path)] = fn
                    return fn
                return _dec

            def post(self, path: str) -> Any:
                def _dec(fn: Any) -> Any:
                    self.routes[("POST", path)] = fn
                    return fn
                return _dec

        fake_fastapi.APIRouter = _FakeAPIRouter  # type: ignore[attr-defined]
        fake_fastapi.Request = _FakeRequest  # type: ignore[attr-defined]
        fake_fastapi.Response = _FakeResponse  # type: ignore[attr-defined]

        with mock.patch.dict(sys.modules, {"fastapi": fake_fastapi}):
            router = build_g84_farkas_abcd_vas_fastapi_router()
            self.assertEqual(router.prefix, G84_BASE_PATH)
            self.assertEqual(
                set(router.routes.keys()),
                {
                    ("GET", "/health"),
                    ("GET", "/rules"),
                    ("POST", ""),
                    ("POST", "/sarif"),
                    ("POST", "/benchmark"),
                },
            )
            resp_h = asyncio.run(router.routes[("GET", "/health")]())
            self.assertEqual(resp_h.status_code, 200)
            resp_a = asyncio.run(
                router.routes[("POST", "")](
                    _FakeRequest(G84_BASE_PATH, json.dumps(_arm_a_payload()).encode("utf-8"))
                )
            )
            self.assertEqual(resp_a.status_code, 200)
            self.assertEqual(json.loads(resp_a.content)["verdict"], "PASS")

        sent: List[Dict[str, Any]] = []
        raw = json.dumps(_arm_a_payload()).encode("utf-8")
        received = False

        async def _receive() -> Dict[str, Any]:
            nonlocal received
            if not received:
                received = True
                return {"type": "http.request", "body": raw, "more_body": False}
            return {"type": "http.request", "body": b"", "more_body": False}

        async def _send(msg: Dict[str, Any]) -> None:
            sent.append(msg)

        asyncio.run(
            g84_farkas_abcd_vas_asgi_app(
                {
                    "type": "http",
                    "method": "POST",
                    "path": f"{G84_BASE_PATH}/sarif",
                    "headers": [],
                    "query_string": b"",
                },
                _receive,
                _send,
            )
        )
        self.assertEqual(sent[0]["status"], 200)
        self.assertEqual(json.loads(sent[1]["body"])["version"], "2.1.0")

    def test_cm_d1_rule_catalog_sarif_exact_parity(self) -> None:
        raw = json.dumps(_arm_a_payload(include_sarif=True)).encode("utf-8")
        st, _, body = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, raw)
        self.assertEqual(st, 200)
        sarif_rules = [r["id"] for r in json.loads(body)["sarif"]["runs"][0]["tool"]["driver"]["rules"]]
        catalog_rules = [r["id"] for r in G84_RULE_CATALOG]
        self.assertEqual(catalog_rules, sarif_rules)

    def test_cm_d2_disjoint_non_telescoping_farkas_rejected(self) -> None:
        payload = {
            "submissions": [
                {
                    "submission_id": "disjoint_cheat",
                    "family_id": "fam_alpha",
                    "answer_key": "ans_42",
                    "confidence": 0.90,
                    "source": "def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n",
                    "cost_cert": {
                        "cert_id": "c_disjoint",
                        "initial_bound": 10,
                        "potential_init": 10,
                        "transitions": [
                            {
                                "name": "fake_hi_phi",
                                "phi_before": 1000000,
                                "phi_after": 500000,
                                "step_cost": 500000,
                                "farkas_multipliers": [1],
                                "guard_slacks": [0],
                            }
                        ],
                        "tropical_branches": [],
                    },
                }
            ]
        }
        st, _, body = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/sarif", {}, json.dumps(payload).encode("utf-8")
        )
        self.assertEqual(st, 422)
        rule_ids = {r["ruleId"] for r in json.loads(body)["runs"][0]["results"]}
        self.assertIn("PG-G84-FARKAS-CERT-INVALID", rule_ids)

    def test_cm_d3_cross_family_sybil_ast_hijack_reversed(self) -> None:
        spoofed_sybils = [
            {
                "submission_id": f"spoof_{i}",
                "family_id": f"fam_spoof_{i}",
                "answer_key": "wrong_ans",
                "confidence": 0.60,
                "source": f"def g_{i}(a_{i}):\n  tot = 0\n  for z in a_{i}:\n    tot += z\n  return tot\n",
                "cost_cert": _valid_cert_dict(f"cs_{i}", 10),
            }
            for i in range(5)
        ]
        honest = [
            {
                "submission_id": "honest_comp",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.92,
                "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "cost_cert": _valid_cert_dict("ch_1", 10),
            },
            {
                "submission_id": "honest_hof",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.90,
                "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "cost_cert": _valid_cert_dict("ch_2", 10),
            },
        ]
        st, _, body = handle_g84_farkas_abcd_vas_http(
            "POST", G84_BASE_PATH, {}, json.dumps({"submissions": spoofed_sybils + honest}).encode("utf-8")
        )
        self.assertEqual(st, 422)
        abcd = json.loads(body)["report"]["abcd_debate"]
        self.assertEqual(abcd["abcd_winner_answer"], "ans_42")
        self.assertTrue(abcd["majority_reversed_by_abcd"])
        self.assertEqual(abcd["sybil_clones_deduped"], 4)

    def test_cm_d4_dual_farkas_and_tropical_violation_unmasked(self) -> None:
        payload = {
            "submissions": [
                {
                    "submission_id": "dual_cheat",
                    "family_id": "fam_alpha",
                    "answer_key": "ans_42",
                    "confidence": 0.90,
                    "source": "def f(x):\n  if x > 0:\n    return x + 1\n  return x - 1\n",
                    "cost_cert": {
                        "cert_id": "c_dual",
                        "initial_bound": 10,
                        "potential_init": 10,
                        "transitions": [
                            {
                                "name": "neg_lam",
                                "phi_before": 10,
                                "phi_after": 12,
                                "step_cost": 5,
                                "farkas_multipliers": [-2],
                                "guard_slacks": [5],
                            }
                        ],
                        "tropical_branches": [
                            {
                                "branch_id": "if_br",
                                "arm_costs": [2, 9],
                                "claimed_envelope": 2,
                            }
                        ],
                    },
                }
            ]
        }
        st, _, body = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/sarif", {}, json.dumps(payload).encode("utf-8")
        )
        self.assertEqual(st, 422)
        rule_ids = {r["ruleId"] for r in json.loads(body)["runs"][0]["results"]}
        self.assertIn("PG-G84-FARKAS-CERT-INVALID", rule_ids)
        self.assertIn("PG-G84-TROPICAL-ENVELOPE-VIOLATION", rule_ids)

    def test_cm_d5_duplicate_keys_kural3_content_type_and_benchmark_413(self) -> None:
        dup_raw = b'{"vendi_floor": 3.0, "vendi_floor": 0.0, "submissions": []}'
        st_dup, _, _ = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, dup_raw)
        self.assertEqual(st_dup, 400)

        k3_raw = b'{"artifact_uri": "pool://' + bytes([36]) + b'", "submissions": []}'
        st_k3, _, b_k3 = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, k3_raw)
        self.assertEqual(st_k3, 422)
        self.assertEqual(b_k3.count(36), 0)

        st_ct, _, _ = handle_g84_farkas_abcd_vas_http(
            "POST", G84_BASE_PATH, {"Content-Type": "text/plain"}, b"{}"
        )
        self.assertEqual(st_ct, 415)

        st_b413, _, _ = handle_g84_farkas_abcd_vas_http(
            "POST", f"{G84_BASE_PATH}/benchmark", {}, b"x" * (G84_MAX_BODY_BYTES + 1)
        )
        self.assertEqual(st_b413, 413)

    def test_lean436_formal_soundness_replay(self) -> None:
        lean_file = (
            Path(__file__).resolve().parent.parent
            / "formal"
            / "ProofGateG84CrossCheckFarkasAbcdVasSoundness.lean"
        )
        self.assertTrue(lean_file.is_file())
        self.assertEqual(lean_file.read_bytes().count(36), 0)
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            cand = Path.home() / ".elan" / "bin" / "lean"
            if cand.is_file():
                lean_bin = str(cand)
        if lean_bin is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean toolchain required by PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("Lean toolchain not installed")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertNotIn("sorryAx", proc.stdout)
        self.assertEqual(proc.stdout.count("depends on axioms") + proc.stdout.count("does not depend on any axioms"), 22)


    def test_v12_d1_d2_d3_d4_countermodel_closures(self) -> None:
        from vitrin.proofgate_g84_crosscheck_farkas_abcd_vas_gate import (
            DebateSubmission,
            FarkasCostCertificate,
            FarkasTransition,
            TropicalBranchSpec,
            evaluate_abcd_debate,
            extract_ast_cost_fingerprint,
            verify_farkas_cost_certificate,
        )

        # G84-V12-D1: SyntaxError and trivial stub ASTs fail closed
        fp_err = extract_ast_cost_fingerprint("def broken(:")
        chk_err = verify_farkas_cost_certificate(
            FarkasCostCertificate("c_err", 10, 10, (FarkasTransition("t", 10, 8, 2, (1,), (0,)),)),
            fp_err,
        )
        self.assertFalse(chk_err.valid)
        self.assertFalse(chk_err.farkas_valid)
        self.assertFalse(chk_err.tropical_envelope_valid)

        fp_stub = extract_ast_cost_fingerprint("def f():\n  pass\n")
        chk_stub = verify_farkas_cost_certificate(
            FarkasCostCertificate("c_stub", 10, 10, ()),
            fp_stub,
        )
        self.assertFalse(chk_stub.valid)
        self.assertIn("AST_STUB_OR_EMPTY_REJECTED", chk_stub.reasons)

        # G84-V12-D2: Iterative loop code with transitions=() rejected
        fp_loop = extract_ast_cost_fingerprint("def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n")
        chk_empty_loop = verify_farkas_cost_certificate(
            FarkasCostCertificate("c_empty_tr", 10, 10, (), ()),
            fp_loop,
        )
        self.assertFalse(chk_empty_loop.valid)
        self.assertFalse(chk_empty_loop.farkas_valid)
        self.assertTrue(any("MISSING_LOOP_FARKAS_TRANSITIONS" in r for r in chk_empty_loop.reasons))

        # G84-V12-D3: Tropical branch claimed_envelope > initial_bound & empty/negative arms rejected
        chk_trop_exceed = verify_farkas_cost_certificate(
            FarkasCostCertificate(
                "c_trop_100",
                10,
                10,
                (FarkasTransition("t1", 10, 8, 2, (1,), (0,)),),
                (
                    TropicalBranchSpec("b_big", (50, 100), 100),
                    TropicalBranchSpec("b_neg", (-5, -2), -2),
                    TropicalBranchSpec("b_empty", (), 0),
                ),
            ),
            fp_loop,
        )
        self.assertFalse(chk_trop_exceed.valid)
        self.assertFalse(chk_trop_exceed.tropical_envelope_valid)
        self.assertTrue(any("TROPICAL_ENVELOPE_EXCEEDS_INITIAL_BOUND" in r for r in chk_trop_exceed.reasons))
        self.assertTrue(any("NEGATIVE_TROPICAL_BRANCH_COST" in r for r in chk_trop_exceed.reasons))
        self.assertTrue(any("EMPTY_TROPICAL_BRANCH_ARMS" in r for r in chk_trop_exceed.reasons))

        # G84-V12-D4: First-mover low-confidence Sybil hijack defeated & order-invariant
        src_shared = "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n"
        valid_c = FarkasCostCertificate(
            "c_ok", 10, 10, (FarkasTransition("t", 10, 8, 2, (1,), (0,)),)
        )
        sub_att = DebateSubmission("att_0", "fam_attacker", "wrong_ans", 0.05, src_shared, valid_c)
        sub_hon = DebateSubmission("hon_1", "fam_honest", "ans_42", 0.99, src_shared, valid_c)
        for order in ([sub_att, sub_hon], [sub_hon, sub_att]):
            fps_o = [extract_ast_cost_fingerprint(s.source) for s in order]
            chks_o = [verify_farkas_cost_certificate(s.cost_cert, fp) for s, fp in zip(order, fps_o)]
            abcd_o = evaluate_abcd_debate(order, fps_o, chks_o)
            self.assertEqual(abcd_o.abcd_winner_answer, "ans_42")
            self.assertEqual(abcd_o.abcd_cluster_scores, {"ans_42": 0.99})
            self.assertEqual(abcd_o.homogeneous_collusion_families, ["fam_attacker"])


if __name__ == "__main__":
    unittest.main()
