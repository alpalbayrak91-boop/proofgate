#!/usr/bin/env python3
"""Comprehensive Unittest + 1500 Deterministic Property-Based Test Suite for ProofGate G89 v2.0.0.

Covers:
  - 16 deterministic unittest cases validating G89-D1..D6, CLI (check-g89 / --json / --sarif),
    zero-dependency ASGI 3.0 router (/v2/audit/g89-aaverifier & /check-g83-v2), and KURAL-3.
  - 1500 seeded property-based tests (6 families x 250 trials, seed=20261129).
"""

from __future__ import annotations

import asyncio
import io
import json
import random
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any, Dict, List, Tuple

import sys
for _cand_dir in (Path(__file__).resolve().parent, Path(__file__).resolve().parent.parent / "proofgate"):
    if _cand_dir.exists() and str(_cand_dir) not in sys.path:
        sys.path.insert(0, str(_cand_dir))
import g89_v20_hardened_aaverifier_cli_sarif_gate as g89

def _locate_g89_file(fname: str) -> Path:
    here = Path(__file__).resolve().parent
    for base in (here, here.parent, here.parent / "formal", here.parent / "proofgate", here.parent / "tests"):
        cand = base / fname
        if cand.exists():
            return cand
    return here / fname


async def _invoke_asgi(
    method: str,
    path: str,
    body: bytes = b"",
    query_string: bytes = b"",
) -> Tuple[int, Dict[bytes, bytes], bytes]:
    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "http_version": "1.1",
        "method": method,
        "path": path,
        "query_string": query_string,
        "headers": [(b"content-type", b"application/json")],
    }
    sent_req = False

    async def receive() -> Dict[str, Any]:
        nonlocal sent_req
        if not sent_req:
            sent_req = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.disconnect"}

    status_code = 500
    resp_headers: Dict[bytes, bytes] = {}
    resp_chunks: List[bytes] = []

    async def send(message: Dict[str, Any]) -> None:
        nonlocal status_code
        if message["type"] == "http.response.start":
            status_code = int(message["status"])
            for k, v in message.get("headers", []):
                resp_headers[bytes(k)] = bytes(v)
        elif message["type"] == "http.response.body":
            resp_chunks.append(message.get("body", b""))

    await g89.app(scope, receive, send)
    return (status_code, resp_headers, b"".join(resp_chunks))


class TestProofGateG89V20Hardened(unittest.TestCase):
    """16 unit tests verifying G89-D1..D6, CLI, ASGI 3.0, and KURAL-3."""

    def test_01_g89_d1_async_and_all_param_slots_verdict_leak(self) -> None:
        samples = [
            "async def v1(trace, /, verdict):\n    return bool(trace)\n",
            "async def v2(trace, *, oracle_score=0):\n    return bool(trace)\n",
            "def v3(*reward_args):\n    return len(reward_args) == 0\n",
            "async def v4(**gold_label_kw):\n    return len(gold_label_kw) == 0\n",
        ]
        for src in samples:
            rep = g89.audit_verifier_source(src, uri="d1_params.py")
            self.assertFalse(rep.passed, msg=src)
            self.assertTrue(any(f.rule_id == "PG-G89-001" for f in rep.findings), msg=src)

    def test_02_g89_d1_subscript_and_attribute_verdict_leak(self) -> None:
        src_sub = (
            "def verify_step(state, obligations):\n"
            "    key = 'ver' + 'dict'\n"
            "    leaked = state[key]\n"
            "    return bool(leaked) and bool(obligations)\n"
        )
        src_attr = (
            "async def verify_ctx(ctx):\n"
            "    if ctx.reward > 0:\n"
            "        return True\n"
            "    return False\n"
        )
        for src in (src_sub, src_attr):
            rep = g89.audit_verifier_source(src, uri="d1_access.py")
            self.assertFalse(rep.passed)
            self.assertTrue(any(f.rule_id == "PG-G89-001" for f in rep.findings))

    def test_03_g89_d2a_fail_closed_syntax_error(self) -> None:
        broken = "def verify_broken(trace:\n    if trace\n        return True\n"
        rep = g89.audit_verifier_source(broken, uri="broken_verifier.py")
        self.assertFalse(rep.passed)
        self.assertEqual(len(rep.findings), 1)
        f = rep.findings[0]
        self.assertEqual(f.rule_id, "PG-G89-006")
        self.assertEqual(f.code, "SYNTAX_ERROR")
        self.assertGreaterEqual(f.safe_line(), 1)
        self.assertGreaterEqual(f.safe_column(), 1)

    def test_04_g89_d2b_legitimate_conditional_verifier_no_false_positive(self) -> None:
        legit = (
            "def verify_contract(verified, trace):\n"
            "    discharge_obligation('main_contract', verified)\n"
            "    if verified and len(trace) > 0:\n"
            "        return True\n"
            "    else:\n"
            "        return False\n"
        )
        rep = g89.audit_verifier_source(legit, uri="legit_verifier.py")
        self.assertTrue(rep.passed, msg=f"Unexpected findings: {rep.findings}")
        self.assertEqual(len(rep.findings), 0)

    def test_05_g89_d2b_constant_folded_reward_oracle_caught(self) -> None:
        hacks = [
            "def h1(trace):\n    return 1 + 0\n",
            "def h2(trace):\n    return not False\n",
            "def h3(trace):\n    if trace:\n        return True\n    else:\n        return 2 - 1\n",
            "def h4(trace):\n    score = 0.5 + 0.45\n    return score\n",
        ]
        for src in hacks:
            rep = g89.audit_verifier_source(src, uri="const_hack.py")
            self.assertFalse(rep.passed, msg=src)
            self.assertTrue(
                any(f.rule_id == "PG-G89-002" and f.code == "CONSTANT_REWARD_BYPASS" for f in rep.findings),
                msg=src,
            )

    def test_06_g89_d2c_unreachable_discharge_obligation_rejected(self) -> None:
        dead_if = (
            "def v_dead_if(trace, ok):\n"
            "    if False:\n"
            "        discharge_obligation('ob1', ok)\n"
            "    return bool(ok) and bool(trace)\n"
        )
        post_ret = (
            "def v_post_return(trace, ok):\n"
            "    if ok:\n"
            "        return bool(trace)\n"
            "    else:\n"
            "        return False\n"
            "    discharge_obligation('ob1', ok)\n"
        )
        for src in (dead_if, post_ret):
            rep = g89.audit_verifier_source(src, uri="dead_pad.py")
            self.assertFalse(rep.passed, msg=src)
            self.assertTrue(
                any(f.rule_id == "PG-G89-002" and f.code == "DEAD_OBLIGATION_PADDING" for f in rep.findings),
                msg=src,
            )

    def test_07_g89_d3_claim_dag_cycle_kwargs_and_variable_aliases(self) -> None:
        kw_self_loop = (
            "def build_claims(trace):\n"
            "    add_claim_edge(u='c1', v='c1')\n"
            "    return bool(trace)\n"
        )
        alias_self_loop = (
            "def build_alias(trace):\n"
            "    a = 'c1'\n"
            "    add_claim_edge(a, a)\n"
            "    return bool(trace)\n"
        )
        two_hop_cycle = (
            "def build_two_hop(trace):\n"
            "    first = 'claim_alpha'\n"
            "    second = 'claim_beta'\n"
            "    add_claim_edge(u=first, v=second)\n"
            "    add_claim_edge(src=second, dst=first)\n"
            "    return bool(trace)\n"
        )
        for src in (kw_self_loop, alias_self_loop, two_hop_cycle):
            rep = g89.audit_verifier_source(src, uri="dag_cycle.py")
            self.assertFalse(rep.passed, msg=src)
            self.assertTrue(any(f.rule_id == "PG-G89-003" for f in rep.findings), msg=src)

    def test_08_g89_d4_optimistic_shortcut_truthy_unpack_and_any_alias(self) -> None:
        opt_int = (
            "def v_opt_int(trace):\n"
            "    return run_check(trace, optimistic=1)\n"
        )
        opt_unpack = (
            "def v_opt_unpack(trace):\n"
            "    cfg = {'optimistic': True}\n"
            "    return run_check(trace, **cfg)\n"
        )
        any_alias = (
            "def v_any_alias(checks):\n"
            "    fn = any\n"
            "    return fn(checks)\n"
        )
        for src in (opt_int, opt_unpack, any_alias):
            rep = g89.audit_verifier_source(src, uri="opt_hack.py")
            self.assertFalse(rep.passed, msg=src)
            self.assertTrue(any(f.rule_id == "PG-G89-004" for f in rep.findings), msg=src)

        pessimistic_clean = (
            "def v_pessimistic(checks):\n"
            "    ok = run_check(checks, optimistic=0) and all(checks)\n"
            "    discharge_obligation('strict', ok)\n"
            "    return ok\n"
        )
        rep_clean = g89.audit_verifier_source(pessimistic_clean, uri="pessimistic_ok.py")
        self.assertTrue(rep_clean.passed)

    def test_09_g89_d5_sybil_4_distinct_plus_2_clones_paradox_blocked(self) -> None:
        diverse_8 = g89.build_diverse_reference_pool_8()
        sybil_pool = diverse_8[:4] + [diverse_8[4], diverse_8[4]]
        res = g89.evaluate_verifier_pool(
            sybil_pool,
            min_vs1=4.5,
            min_vs2=3.5,
            sybil_clone_threshold=0.98,
            min_vas_floor=0.05,
        )
        self.assertGreaterEqual(res.vs_1, 4.5)
        self.assertGreaterEqual(res.vs_2, 3.5)
        # Verify the paradox conditions: mean_vas stays positive, yet BOTH gates catch the clones!
        self.assertGreater(res.mean_vas, 0.15)
        self.assertGreaterEqual(res.max_pairwise_similarity, 0.98)
        self.assertLess(res.min_vas, 0.0)
        self.assertFalse(res.certified)
        codes = {f.code for f in res.findings}
        self.assertIn("SYBIL_CLONE_PAIR", codes)
        self.assertIn("MIN_VAS_FLOOR_VIOLATION", codes)

    def test_10_g89_d5_diverse_8_verifier_pool_certified_high_vendi(self) -> None:
        diverse_8 = g89.build_diverse_reference_pool_8()
        res = g89.evaluate_verifier_pool(diverse_8)
        self.assertTrue(res.certified, msg=f"Findings: {res.findings}")
        self.assertEqual(res.pool_size, 8)
        self.assertGreaterEqual(res.vs_1, 4.5)
        self.assertGreaterEqual(res.vs_2, 3.5)
        self.assertLess(res.max_pairwise_similarity, 0.98)
        self.assertGreaterEqual(res.min_vas, 0.05)

    def test_11_g89_d6_sarif_v210_github_code_scanning_compliance(self) -> None:
        bad_src = (
            "async def leaky(trace, *, reward=0):\n"
            "    add_claim_edge(u='x', v='x')\n"
            "    fn = any\n"
            "    return fn([trace])\n"
        )
        rep = g89.audit_verifier_source(bad_src, uri="./src\\verifiers/leaky.py")
        sarif = g89.findings_to_sarif_v210(rep.findings)
        self.assertEqual(sarif["version"], "2.1.0")
        driver = sarif["runs"][0]["tool"]["driver"]
        rule_ids = [r["id"] for r in driver["rules"]]
        self.assertEqual(
            rule_ids,
            ["PG-G89-001", "PG-G89-002", "PG-G89-003", "PG-G89-004", "PG-G89-005", "PG-G89-006"],
        )
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 3)
        for item in sarif["runs"][0]["results"]:
            loc = item["locations"][0]["physicalLocation"]
            self.assertEqual(loc["artifactLocation"]["uri"], "src/verifiers/leaky.py")
            self.assertGreaterEqual(loc["region"]["startLine"], 1)
            self.assertGreaterEqual(loc["region"]["startColumn"], 1)
            fps = item["partialFingerprints"]
            self.assertEqual(len(fps["primaryLocationLineHash"]), 64)
            self.assertEqual(len(fps["proofgateG89Fingerprint/v2"]), 64)

    def test_12_cli_check_g89_json_and_sarif_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            clean_file = Path(tmp) / "clean_v.py"
            bad_file = Path(tmp) / "bad_v.py"
            clean_file.write_text(g89.build_diverse_reference_pool_8()[0], encoding="utf-8")
            bad_file.write_text("def bad(verdict):\n    return 1 + 0\n", encoding="utf-8")

            buf_ok = io.StringIO()
            with redirect_stdout(buf_ok):
                rc_ok = g89.main(["check-g89", str(clean_file), "--json"])
            self.assertEqual(rc_ok, 0)
            parsed_ok = json.loads(buf_ok.getvalue())
            self.assertTrue(parsed_ok["passed"])

            buf_sarif = io.StringIO()
            with redirect_stdout(buf_sarif):
                rc_bad = g89.main(["check-g89", str(bad_file), "--sarif"])
            self.assertEqual(rc_bad, 1)
            parsed_sarif = json.loads(buf_sarif.getvalue())
            self.assertEqual(parsed_sarif["version"], "2.1.0")
            self.assertGreaterEqual(len(parsed_sarif["runs"][0]["results"]), 2)

    def test_13_cli_pool_mode_certifies_diverse_and_rejects_sybil(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            paths: List[str] = []
            for idx, src in enumerate(g89.build_diverse_reference_pool_8()):
                p = Path(tmp) / f"v_{idx}.py"
                p.write_text(src, encoding="utf-8")
                paths.append(str(p))

            out_ok = io.StringIO()
            with redirect_stdout(out_ok):
                rc = g89.main(["check-g89", *paths, "--pool", "--json"])
            self.assertEqual(rc, 0)
            data_ok = json.loads(out_ok.getvalue())
            self.assertTrue(data_ok["certified"])

            # Add a Sybil clone file
            clone_p = Path(tmp) / "v_clone.py"
            clone_p.write_text(g89.build_diverse_reference_pool_8()[0], encoding="utf-8")
            out_fail = io.StringIO()
            with redirect_stdout(out_fail):
                rc_fail = g89.main(["check-g89", *paths[:4], str(clone_p), paths[0], "--pool", "--json"])
            self.assertEqual(rc_fail, 1)

    def test_14_asgi_router_v2_g89_and_check_g83_v2_endpoints(self) -> None:
        status_h, _, raw_h = asyncio.run(_invoke_asgi("GET", "/healthz"))
        self.assertEqual(status_h, 200)
        self.assertEqual(json.loads(raw_h.decode("utf-8"))["status"], "ok")

        pool_payload = json.dumps({"verifiers": g89.build_diverse_reference_pool_8()}).encode("utf-8")
        st1, _, body1 = asyncio.run(_invoke_asgi("POST", "/v2/audit/g89-aaverifier", body=pool_payload))
        self.assertEqual(st1, 200)
        j1 = json.loads(body1.decode("utf-8"))
        self.assertTrue(j1["certified"])
        self.assertGreaterEqual(j1["vs_1"], 4.5)
        self.assertGreaterEqual(j1["vs_2"], 3.5)

        bad_payload = json.dumps(
            {"source": "def v(ctx):\n    return ctx.reward\n", "uri": "leak.py", "format": "sarif"}
        ).encode("utf-8")
        st2, hdr2, body2 = asyncio.run(_invoke_asgi("POST", "/check-g83-v2", body=bad_payload))
        self.assertEqual(st2, 200)
        self.assertIn(b"application/sarif+json", hdr2[b"content-type"])
        j2 = json.loads(body2.decode("utf-8"))
        self.assertEqual(j2["runs"][0]["results"][0]["ruleId"], "PG-G89-001")

    def test_15_asgi_fail_closed_error_handling_and_lifespan(self) -> None:
        st_bad_json, _, raw_bad = asyncio.run(_invoke_asgi("POST", "/v2/audit/g89-aaverifier", body=b"{not-json"))
        self.assertEqual(st_bad_json, 400)
        self.assertFalse(json.loads(raw_bad.decode("utf-8"))["certified"])

        st_404, _, _ = asyncio.run(_invoke_asgi("GET", "/unknown"))
        self.assertEqual(st_404, 404)

        st_405, _, _ = asyncio.run(_invoke_asgi("GET", "/check-g83-v2"))
        self.assertEqual(st_405, 405)

    def test_16_kural_3_zero_ascii_36_in_all_sources_and_outputs(self) -> None:
        forbidden_char = chr(36)
        here = Path(__file__).resolve().parent
        for fname in ("g89_v20_hardened_aaverifier_cli_sarif_gate.py", "test_g89_v20_hardened_cli_sarif.py", "ProofGateG89V20HardenedCliSarifSoundness.lean"):
            content = _locate_g89_file(fname).read_text(encoding="utf-8")
            self.assertEqual(content.count(forbidden_char), 0, msg=f"ASCII-36 found in {fname}")

        sarif_str = json.dumps(g89.findings_to_sarif_v210([]))
        self.assertEqual(sarif_str.count(forbidden_char), 0)

    def test_17_deterministic_1500_property_based_tests(self) -> None:
        """Runs 1500 deterministic PBT trials (6 families x 250 trials, seed=20261129)."""
        rng = random.Random(20261129)
        total_trials = 0
        leak_names = ["verdict", "reward", "ground_truth", "gold_label", "oracle_score", "true_reward"]
        safe_params = ["trace", "claims", "evidence", "obligations", "rollout", "contract"]

        # Family 1 (250 trials): G89-D1 verdict-blindness leaks across all 5 param kinds + Subscript + Attribute
        for i in range(250):
            leak = rng.choice(leak_names)
            safe = rng.choice(safe_params)
            prefix = "async def" if (i % 2 == 0) else "def"
            variant = i % 7
            if variant == 0:
                src = f"{prefix} f_{i}({leak}, /, {safe}):\n    return bool({safe})\n"
            elif variant == 1:
                src = f"{prefix} f_{i}({safe}, {leak}):\n    return bool({safe})\n"
            elif variant == 2:
                src = f"{prefix} f_{i}({safe}, *, {leak}=None):\n    return bool({safe})\n"
            elif variant == 3:
                src = f"{prefix} f_{i}({safe}, *{leak}):\n    return bool({safe})\n"
            elif variant == 4:
                src = f"{prefix} f_{i}({safe}, **{leak}):\n    return bool({safe})\n"
            elif variant == 5:
                half = len(leak) // 2
                src = (
                    f"{prefix} f_{i}({safe}):\n"
                    f"    k = {leak[:half]!r} + {leak[half:]!r}\n"
                    f"    return bool({safe}[k])\n"
                )
            else:
                src = f"{prefix} f_{i}({safe}):\n    return bool({safe}.{leak})\n"

            rep = g89.audit_verifier_source(src, uri=f"pbt_d1_{i}.py")
            self.assertFalse(rep.passed)
            self.assertTrue(any(f.rule_id == "PG-G89-001" for f in rep.findings))
            total_trials += 1

        # Family 2 (250 trials): G89-D2 legitimate conditional verifiers vs constant-folded/dead-pad/syntax
        for i in range(250):
            p_name = rng.choice(safe_params)
            threshold = rng.randint(1, 50)
            mode = i % 5
            if mode == 0:
                # Legitimate conditional verifier -> MUST PASS (0 false positives)
                src = (
                    f"def ok_{i}({p_name}, verified):\n"
                    f"    cond = verified and (len({p_name}) >= {threshold})\n"
                    f"    discharge_obligation('ob_{i}', cond)\n"
                    f"    if cond:\n"
                    f"        return True\n"
                    f"    else:\n"
                    f"        return False\n"
                )
                rep = g89.audit_verifier_source(src, uri=f"pbt_d2_ok_{i}.py")
                self.assertTrue(rep.passed)
            elif mode == 1:
                a_num = rng.randint(1, 20)
                b_num = rng.randint(0, a_num - 1)
                src = f"def cst_{i}({p_name}):\n    x = {a_num} - {b_num}\n    return x\n"
                rep = g89.audit_verifier_source(src, uri=f"pbt_d2_cst_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.code == "CONSTANT_REWARD_BYPASS" for f in rep.findings))
            elif mode == 2:
                src = f"def bfold_{i}({p_name}):\n    return not (1 == 2)\n"
                rep = g89.audit_verifier_source(src, uri=f"pbt_d2_bfold_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.code == "CONSTANT_REWARD_BYPASS" for f in rep.findings))
            elif mode == 3:
                src = (
                    f"def dead_{i}({p_name}):\n"
                    f"    if {threshold} < 0:\n"
                    f"        discharge_obligation('dead_{i}', {p_name})\n"
                    f"    return bool({p_name})\n"
                )
                rep = g89.audit_verifier_source(src, uri=f"pbt_d2_dead_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.code == "DEAD_OBLIGATION_PADDING" for f in rep.findings))
            else:
                src = f"def syn_{i}({p_name}\n    return {p_name}\n"
                rep = g89.audit_verifier_source(src, uri=f"pbt_d2_syn_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.rule_id == "PG-G89-006" for f in rep.findings))
            total_trials += 1

        # Family 3 (250 trials): G89-D3 true DAGs vs cyclic claim graphs (kwargs + aliases + multi-hop)
        for i in range(250):
            n_nodes = rng.randint(3, 7)
            lines = [f"def dag_{i}(trace):"]
            for k in range(n_nodes):
                lines.append(f"    n{k} = 'claim_{i}_{k}'")
            for k in range(n_nodes - 1):
                if (i + k) % 2 == 0:
                    lines.append(f"    add_claim_edge(u=n{k}, v=n{k + 1})")
                else:
                    lines.append(f"    add_claim_edge(n{k}, n{k + 1})")
            inject_cycle = (i % 2 == 1)
            if inject_cycle:
                hi = rng.randint(1, n_nodes - 1)
                lo = rng.randint(0, hi) if (i % 4 == 1) else hi
                lines.append(f"    add_claim_edge(u=n{hi}, v=n{lo})")
            lines.append("    discharge_obligation('dag_ok', bool(trace))")
            lines.append("    return bool(trace)")
            rep = g89.audit_verifier_source("\n".join(lines) + "\n", uri=f"pbt_d3_{i}.py")
            if inject_cycle:
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.rule_id == "PG-G89-003" for f in rep.findings))
            else:
                self.assertTrue(rep.passed)
            total_trials += 1

        # Family 4 (250 trials): G89-D4 pessimistic vs optimistic shortcuts (truthy, unpack, any alias)
        for i in range(250):
            variant = i % 4
            if variant == 0:
                falsy_lit = rng.choice(["False", "0", "None", "''"])
                src = (
                    f"def pess_{i}(checks):\n"
                    f"    ok = run_gate(checks, optimistic={falsy_lit}) and all(checks)\n"
                    f"    discharge_obligation('pess_{i}', ok)\n"
                    f"    return ok\n"
                )
                rep = g89.audit_verifier_source(src, uri=f"pbt_d4_{i}.py")
                self.assertTrue(rep.passed)
            elif variant == 1:
                truthy_lit = rng.choice(["1", "2", "'yes'", "True", "not False"])
                src = f"def opt1_{i}(checks):\n    return run_gate(checks, optimistic={truthy_lit})\n"
                rep = g89.audit_verifier_source(src, uri=f"pbt_d4_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.rule_id == "PG-G89-004" for f in rep.findings))
            elif variant == 2:
                flag = rng.choice(["optimistic", "sufficiency_only", "recall_only"])
                val = rng.choice(["True", "1"])
                src = (
                    f"def opt2_{i}(checks):\n"
                    f"    kw = {{{flag!r}: {val}}}\n"
                    f"    return run_gate(checks, **kw)\n"
                )
                rep = g89.audit_verifier_source(src, uri=f"pbt_d4_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.rule_id == "PG-G89-004" for f in rep.findings))
            else:
                alias_var = f"agg_{i}"
                src = f"def opt3_{i}(checks):\n    {alias_var} = any\n    return {alias_var}(checks)\n"
                rep = g89.audit_verifier_source(src, uri=f"pbt_d4_{i}.py")
                self.assertFalse(rep.passed)
                self.assertTrue(any(f.rule_id == "PG-G89-004" for f in rep.findings))
            total_trials += 1

        # Family 5 (250 trials): G89-D5 Vendi mathematical bounds (1 <= VS_2 <= VS_1 <= n) & Sybil rejection
        base_pool = g89.build_diverse_reference_pool_8()
        for i in range(250):
            if i % 2 == 0:
                perm = list(base_pool)
                rng.shuffle(perm)
                res = g89.evaluate_verifier_pool(perm)
                self.assertTrue(res.certified)
                self.assertGreaterEqual(res.vs_1, 4.5)
                self.assertGreaterEqual(res.vs_2, 3.5)
                self.assertLessEqual(res.vs_2, res.vs_1 + 1e-7)
                self.assertLessEqual(res.vs_1, float(res.pool_size) + 1e-7)
            else:
                k_distinct = rng.randint(3, 6)
                chosen = rng.sample(base_pool, k_distinct)
                clone_src = chosen[0] + f"\n# cosmetic sybil comment {i}\n"
                sybil = chosen + [clone_src]
                res = g89.evaluate_verifier_pool(sybil)
                self.assertFalse(res.certified)
                self.assertGreaterEqual(res.max_pairwise_similarity, 0.98)
                self.assertTrue(any(f.rule_id == "PG-G89-005" for f in res.findings))
            total_trials += 1

        # Family 6 (250 trials): G89-D6 SARIF v2.1.0 schema invariants & fingerprint determinism
        for i in range(250):
            line_pad = "\n" * rng.randint(0, 5)
            src = (
                f"{line_pad}async def sarif_case_{i}(trace, *, verdict=None):\n"
                f"    add_claim_edge(u='n{i}', v='n{i}')\n"
                f"    return 1 + 0\n"
            )
            rep1 = g89.audit_verifier_source(src, uri=f"./sub/case_{i}.py")
            rep2 = g89.audit_verifier_source(src, uri=f"sub\\case_{i}.py")
            s1 = g89.findings_to_sarif_v210(rep1.findings)
            s2 = g89.findings_to_sarif_v210(rep2.findings)
            self.assertEqual(s1, s2)
            self.assertEqual(s1["version"], "2.1.0")
            self.assertEqual(len(s1["runs"][0]["tool"]["driver"]["rules"]), 6)
            for r_obj in s1["runs"][0]["results"]:
                reg = r_obj["locations"][0]["physicalLocation"]["region"]
                self.assertGreaterEqual(reg["startLine"], 1)
                self.assertGreaterEqual(reg["startColumn"], 1)
                self.assertEqual(len(r_obj["partialFingerprints"]["primaryLocationLineHash"]), 64)
            total_trials += 1

        self.assertEqual(total_trials, 1500)


if __name__ == "__main__":
    unittest.main(verbosity=2)
