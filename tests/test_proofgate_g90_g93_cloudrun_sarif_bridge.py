"""Unittest and pytest verification suite for ProofGate G90-G93 Cloud Run & GitHub Action SARIF 2.1.0 Bridge.

Guards optional G90-G93 bridge imports with try/except ModuleNotFoundError + unittest.skipIf
and consolidates TestCase methods for 1-to-1 unittest discover and pytest parity.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import ast
import asyncio
import importlib.abc
import inspect
import io
import json
import math
import random
import sys
import tempfile
import types
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

_G90_G93_BRIDGE_IMPORT_ERROR: Optional[str] = None
try:
    from proofgate.g90_g93_cloudrun_sarif_bridge import (
        CI_BOOL_PENALTY,
        CI_FLOOR_PENALTY,
        CI_NONINT_PENALTY,
        CI_SCORE_LOCK80,
        CI_SCORE_MAX,
        CI_SCORE_MIN,
        ProofGateG90G93CloudRunASGIApp,
        SARIF_RULES_CATALOG,
        dispatch_g90_g93_get,
        dispatch_g90_g93_post_raw,
        g90_g93_ci_sarif_release_gate,
        handle_g90_g93_cloudrun_http,
        rfc6962_leaf_hash,
        rfc6962_merkle_root,
        rfc6962_node_hash,
        run_github_action_sarif_cli,
    )
    from proofgate.g91_proteus_reforge_adaptr4j_gate import verify_pure_ast_zero_call
    from tests.test_proofgate_g90_g93_unified_registry import (
        _g90_clean_payload,
        _g91_clean_payload,
        _g92_clean_payload,
        _g93_clean_payload,
    )
except ModuleNotFoundError as _exc_bridge:
    _G90_G93_BRIDGE_IMPORT_ERROR = f"{type(_exc_bridge).__name__}: {_exc_bridge}"


def _clean_pr_bundle(pr_id: str = "PR-2026-1129-CLOUDRUN-SARIF") -> Dict[str, Any]:
    return {
        "pr_id": pr_id,
        "commit_sha": "cd4555e7d81500112233445566778899aabbccdd",
        "required_gates": ["g90", "g91", "g92", "g93"],
        "gates": {
            "g90": _g90_clean_payload(),
            "g91": _g91_clean_payload(),
            "g92": _g92_clean_payload(),
            "g93": _g93_clean_payload(),
        },
    }


def _run_cloudrun_asgi(
    method: str,
    path: str,
    raw_headers: List[Tuple[bytes, bytes]],
    body_chunks: List[bytes],
    query_string: bytes = b"",
) -> Tuple[int, Dict[str, str], bytes]:
    app = ProofGateG90G93CloudRunASGIApp()
    sent: List[Dict[str, Any]] = []
    idx = 0

    async def receive() -> Dict[str, Any]:
        nonlocal idx
        if idx < len(body_chunks):
            c = body_chunks[idx]
            idx += 1
            return {"type": "http.request", "body": c, "more_body": idx < len(body_chunks)}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    scope = {
        "type": "http",
        "method": method,
        "path": path,
        "query_string": query_string,
        "headers": raw_headers,
    }
    asyncio.run(app(scope, receive, send))
    assert len(sent) == 2
    hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in sent[0]["headers"]}
    return int(sent[0]["status"]), hdrs, bytes(sent[1]["body"])


@unittest.skipIf(
    _G90_G93_BRIDGE_IMPORT_ERROR is not None,
    f"Optional ProofGate G90-G93 CloudRun SARIF bridge modules unavailable: {_G90_G93_BRIDGE_IMPORT_ERROR}",
)
class TestProofGateG90G93CloudRunSarifBridge(unittest.TestCase):
    def test_01_pure_ast_5ring_ci_release_gate_and_500_pbt(self) -> None:
        meta = verify_pure_ast_zero_call(g90_g93_ci_sarif_release_gate)
        self.assertIs(meta["zero_co_names"], True)
        self.assertEqual(meta["co_names"], ())

        tree = ast.parse(inspect.getsource(g90_g93_ci_sarif_release_gate))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Call, ast.Attribute, ast.Try))

        self.assertEqual(g90_g93_ci_sarif_release_gate(60, 60, 60, 60, 60), CI_SCORE_MIN)
        self.assertEqual(CI_SCORE_MIN, 8000)
        self.assertEqual(g90_g93_ci_sarif_release_gate(80, 80, 80, 80, 80), CI_SCORE_LOCK80)
        self.assertEqual(CI_SCORE_LOCK80, 36000)
        self.assertEqual(g90_g93_ci_sarif_release_gate(100, 100, 100, 100, 100), CI_SCORE_MAX)
        self.assertEqual(CI_SCORE_MAX, 76000)
        self.assertEqual(g90_g93_ci_sarif_release_gate(True, 80, 80, 80, 80), CI_BOOL_PENALTY)
        self.assertEqual(CI_BOOL_PENALTY, -38000)
        self.assertEqual(g90_g93_ci_sarif_release_gate(None, 80, 80, 80, 80), CI_NONINT_PENALTY)
        self.assertEqual(CI_NONINT_PENALTY, -34000)
        self.assertEqual(g90_g93_ci_sarif_release_gate(math.nan, 80, 80, 80, 80), CI_NONINT_PENALTY)
        self.assertEqual(g90_g93_ci_sarif_release_gate(101, 80, 80, 80, 80), CI_NONINT_PENALTY)
        self.assertEqual(g90_g93_ci_sarif_release_gate(59, 100, 100, 100, 100), CI_FLOOR_PENALTY)
        self.assertEqual(CI_FLOOR_PENALTY, -30000)

        rng = random.Random(202611292135)
        for _ in range(500):
            s = [rng.randint(60, 99) for _ in range(5)]
            base = g90_g93_ci_sarif_release_gate(*s)
            self.assertGreaterEqual(base, CI_SCORE_MIN)
            self.assertLessEqual(base, CI_SCORE_MAX)
            self.assertEqual(g90_g93_ci_sarif_release_gate(s[1], s[2], s[3], s[4], s[0]), base)
            self.assertEqual(g90_g93_ci_sarif_release_gate(s[4], s[3], s[2], s[1], s[0]), base)
            self.assertGreaterEqual(g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4]) - base, 220)
            h_adj = (
                g90_g93_ci_sarif_release_gate(s[0] + 1, s[1] + 1, s[2], s[3], s[4])
                - g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4])
                - g90_g93_ci_sarif_release_gate(s[0], s[1] + 1, s[2], s[3], s[4])
                + base
            )
            self.assertEqual(h_adj, 3)
            h_nonadj = (
                g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2] + 1, s[3], s[4])
                - g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4])
                - g90_g93_ci_sarif_release_gate(s[0], s[1], s[2] + 1, s[3], s[4])
                + base
            )
            self.assertEqual(h_nonadj, 0)

    def test_02_asgi_lifespan_health_rules_and_zero_deletion_hooks(self) -> None:
        app = ProofGateG90G93CloudRunASGIApp()
        events = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]
        sent: List[Dict[str, Any]] = []

        async def receive() -> Dict[str, Any]:
            return events.pop(0)

        async def send(msg: Dict[str, Any]) -> None:
            sent.append(msg)

        asyncio.run(app({"type": "lifespan"}, receive, send))
        self.assertEqual([m["type"] for m in sent], ["lifespan.startup.complete", "lifespan.shutdown.complete"])

        st_h, _, b_h = _run_cloudrun_asgi("GET", "/v1/audit/pr/health", [], [b""])
        self.assertEqual(st_h, 200)
        h = json.loads(b_h.decode("utf-8"))
        self.assertIs(h["ok"], True)
        self.assertEqual(h["chr36"], 0)
        self.assertEqual(h["witnesses_bps"]["ci_release_max_bps"], 76000)
        self.assertEqual(len(h["pure_ast_audits"]), 6)

        st_r, _, b_r = _run_cloudrun_asgi("GET", "/v1/audit/pr/rules", [], [b""])
        self.assertEqual(st_r, 200)
        r = json.loads(b_r.decode("utf-8"))
        self.assertEqual(r["rule_count"], len(SARIF_RULES_CATALOG))
        self.assertEqual(len(SARIF_RULES_CATALOG), 8)

        self.assertIsNone(dispatch_g90_g93_get("/v2/audit/health"))
        self.assertIsNone(dispatch_g90_g93_get("/health"))
        self.assertIsNone(dispatch_g90_g93_post_raw("/v2/audit/optcert-ebh", {}, b"{}"))
        hook_res = dispatch_g90_g93_get("/v1/audit/pr/rules")
        self.assertIsNotNone(hook_res)
        assert hook_res is not None
        self.assertEqual(hook_res[0], 200)

    def test_03_e2e_4gate_allow_sarif_and_chunked_determinism(self) -> None:
        raw = json.dumps(_clean_pr_bundle()).encode("utf-8")
        hdrs = [(b"content-type", b"application/json"), (b"content-length", str(len(raw)).encode("latin-1"))]
        mid = len(raw) // 2
        st1, h1, b1 = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw[:mid], raw[mid:]])
        st2, h2, b2 = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw])
        self.assertEqual(st1, 200)
        self.assertEqual(st2, 200)
        self.assertEqual(b1, b2)
        self.assertEqual(h1["content-type"], "application/sarif+json; charset=utf-8")
        self.assertEqual(h1["x-proofgate-merge-decision"], "ALLOW")
        self.assertEqual(h1["x-proofgate-merkle-root-sha256"], h2["x-proofgate-merkle-root-sha256"])
        self.assertEqual(len(h1["x-proofgate-merkle-root-sha256"]), 64)

        sarif = json.loads(b1.decode("utf-8"))
        self.assertEqual(sarif["version"], "2.1.0")
        run0 = sarif["runs"][0]
        self.assertEqual(len(run0["tool"]["driver"]["rules"]), 8)
        self.assertEqual(run0["results"], [])
        inv0 = run0["invocations"][0]
        self.assertIs(inv0["executionSuccessful"], True)
        self.assertEqual(inv0["exitCode"], 0)
        self.assertGreaterEqual(inv0["properties"]["ci_release_bps"], CI_SCORE_LOCK80)
        self.assertEqual(inv0["properties"]["rfc6962_merkle_root_sha256"], h1["x-proofgate-merkle-root-sha256"])

    def test_04_single_gate_veto_returns_422_sarif_and_respects_fail_on_findings(self) -> None:
        bundle = _clean_pr_bundle("PR-2026-1129-POISON-G91")
        bundle["gates"]["g91"]["source"] = "from pycomm3 import LogixDriver as PLC\nwith PLC('10.0.0.5') as d:\n    pass\n"
        raw = json.dumps(bundle).encode("utf-8")
        hdrs = [(b"content-type", b"application/json"), (b"content-length", str(len(raw)).encode("latin-1"))]

        st_block, h_block, b_block = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw])
        self.assertEqual(st_block, 422)
        self.assertEqual(h_block["x-proofgate-merge-decision"], "BLOCK")
        self.assertEqual(int(h_block["x-proofgate-ci-release-bps"]), CI_FLOOR_PENALTY)
        sarif = json.loads(b_block.decode("utf-8"))
        self.assertIs(sarif["runs"][0]["invocations"][0]["executionSuccessful"], False)
        self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-PR-QUORUM-G91-BLOCK")

        st_200, h_200, _ = _run_cloudrun_asgi(
            "POST", "/v1/audit/pr/sarif", hdrs, [raw], query_string=b"fail_on_findings=false"
        )
        self.assertEqual(st_200, 200)
        self.assertEqual(h_200["x-proofgate-merge-decision"], "BLOCK")

    def test_05_security_hardening_cr_h1_to_cr_h4(self) -> None:
        st_u1, _, _ = handle_g90_g93_cloudrun_http("GET", "/v1/audit/" + chr(36) + "probe", {}, b"")
        st_u2, _, _ = handle_g90_g93_cloudrun_http("GET", "/v1/audit/%24probe", {}, b"")
        self.assertEqual(st_u1, 422)
        self.assertEqual(st_u2, 422)
        bad_body = ("{\"pr_id\":\"" + chr(36) + "1\"}").encode("utf-8")
        st_b36, _, _ = handle_g90_g93_cloudrun_http(
            "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": str(len(bad_body))}, bad_body
        )
        self.assertEqual(st_b36, 422)

        st_dup_hdr, _, _ = _run_cloudrun_asgi(
            "POST",
            "/v1/audit/pr",
            [(b"content-type", b"application/json"), (b"content-length", b"2"), (b"content-length", b"2")],
            [b"{}"],
        )
        self.assertEqual(st_dup_hdr, 400)

        st_te_cl, _, _ = _run_cloudrun_asgi(
            "POST",
            "/v1/audit/pr",
            [(b"content-type", b"application/json"), (b"transfer-encoding", b"chunked"), (b"content-length", b"2")],
            [b"{}"],
        )
        self.assertEqual(st_te_cl, 400)

        st_cl_mis, _, _ = handle_g90_g93_cloudrun_http(
            "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": "99"}, b"{}"
        )
        self.assertEqual(st_cl_mis, 400)

        dup_json = b'{"pr_id":"A","pr_id":"B","commit_sha":"123","gates":{}}'
        st_dup_k, _, b_dup_k = handle_g90_g93_cloudrun_http(
            "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": str(len(dup_json))}, dup_json
        )
        self.assertEqual(st_dup_k, 422)
        self.assertEqual(json.loads(b_dup_k.decode())["error"], "REJECT_DUPLICATE_JSON_KEY")

        raw = json.dumps(_clean_pr_bundle()).encode("utf-8")
        st_fmt, _, _ = handle_g90_g93_cloudrun_http(
            "POST", "/v1/audit/pr?format=xml", {"Content-Type": "application/json", "Content-Length": str(len(raw))}, raw
        )
        self.assertEqual(st_fmt, 422)
        st_bool, _, _ = handle_g90_g93_cloudrun_http(
            "POST",
            "/v1/audit/pr?fail_on_findings=enable",
            {"Content-Type": "application/json", "Content-Length": str(len(raw))},
            raw,
        )
        self.assertEqual(st_bool, 422)

    def test_06_rfc6962_merkle_domain_separation_and_tamper_sensitivity(self) -> None:
        leaves = [b"g90-a", b"g91-b", b"g92-c", b"g93-d"]
        root1 = rfc6962_merkle_root(leaves)
        h01 = rfc6962_node_hash(rfc6962_leaf_hash(leaves[0]), rfc6962_leaf_hash(leaves[1]))
        h23 = rfc6962_node_hash(rfc6962_leaf_hash(leaves[2]), rfc6962_leaf_hash(leaves[3]))
        self.assertEqual(root1, rfc6962_node_hash(h01, h23).hex())
        root2 = rfc6962_merkle_root([b"g90-a", b"g91-b", b"g92-c", b"g93-e"])
        self.assertNotEqual(root1, root2)
        self.assertNotEqual(rfc6962_leaf_hash(h01 + h23).hex(), root1)

    def test_07_github_action_cli_allow_block_and_error_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            b_ok = tmp_path / "bundle_ok.json"
            b_ok.write_text(json.dumps(_clean_pr_bundle()), encoding="utf-8")
            sarif_ok = tmp_path / "ok.sarif"
            rec_ok = tmp_path / "ok_receipt.json"
            sum_ok = tmp_path / "ok_summary.md"
            gh_out = tmp_path / "gh_output.txt"
            rc_ok = run_github_action_sarif_cli(
                [
                    "--bundle", str(b_ok),
                    "--sarif-out", str(sarif_ok),
                    "--receipt-out", str(rec_ok),
                    "--summary-out", str(sum_ok),
                    "--github-output", str(gh_out),
                ]
            )
            self.assertEqual(rc_ok, 0)
            self.assertTrue(sarif_ok.is_file() and rec_ok.is_file() and sum_ok.is_file() and gh_out.is_file())
            self.assertIn("merge_decision=ALLOW", gh_out.read_text(encoding="utf-8"))
            self.assertIn("0.0000 USD", sum_ok.read_text(encoding="utf-8"))
            self.assertNotIn(chr(36), sum_ok.read_text(encoding="utf-8"))

            bad_bundle = _clean_pr_bundle("PR-BLOCK-G93")
            bad_bundle["gates"]["g93"]["candidate_source"] = "def check_pr(b):\n    return legacy_verify_v1(b)\n"
            b_bad = tmp_path / "bundle_bad.json"
            b_bad.write_text(json.dumps(bad_bundle), encoding="utf-8")
            sarif_bad = tmp_path / "bad.sarif"
            rc_bad = run_github_action_sarif_cli(["--bundle", str(b_bad), "--sarif-out", str(sarif_bad)])
            self.assertEqual(rc_bad, 1)
            s_bad = json.loads(sarif_bad.read_text(encoding="utf-8"))
            self.assertEqual(s_bad["runs"][0]["results"][0]["ruleId"], "PG-PR-QUORUM-G93-BLOCK")

            self.assertEqual(run_github_action_sarif_cli(["--bundle", str(tmp_path / "missing.json")]), 2)

    def test_08_zero_chr36_across_all_bridge_artifacts(self) -> None:
        for rel in (
            "proofgate/g90_g93_cloudrun_sarif_bridge.py",
            "tests/test_proofgate_g90_g93_cloudrun_sarif_bridge.py",
            "formal/ProofGateG90G93CloudRunSarifSoundness.lean",
            "deploy/proofgate_g90_g93_cloudrun_sarif_ci.yml",
        ):
            p = _ROOT / rel
            self.assertTrue(p.is_file(), f"Missing artifact: {rel}")
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"chr(36) found in {rel}")


class _BlockOptionalBridgeFinder(importlib.abc.MetaPathFinder):
    def __init__(self, prefixes: Sequence[str]) -> None:
        self._prefixes = tuple(prefixes)

    def find_spec(self, fullname: str, path: Any, target: Any = None) -> Any:
        if any(fullname == p or fullname.startswith(p + ".") for p in self._prefixes):
            raise ModuleNotFoundError(f"Simulated missing optional module: {fullname}")
        return None


class TestG90G93CloudRunBridgeOptionalImportGuard(unittest.TestCase):
    def test_09_missing_bridge_modules_skip_cleanly_without_loader_crash(self) -> None:
        blocked = (
            "proofgate.g90_g93_cloudrun_sarif_bridge",
            "proofgate.g91_proteus_reforge_adaptr4j_gate",
        )
        finder = _BlockOptionalBridgeFinder(blocked)
        saved = {k: sys.modules.pop(k) for k in list(sys.modules) if k in blocked}
        sys.meta_path.insert(0, finder)
        try:
            src = Path(__file__).read_text(encoding="utf-8")
            isolated_mod = types.ModuleType("_isolated_test_g90_g93_bridge_missing")
            isolated_mod.__file__ = str(Path(__file__).resolve())
            exec(compile(src, str(Path(__file__).resolve()), "exec"), isolated_mod.__dict__)
            self.assertIsNotNone(isolated_mod._G90_G93_BRIDGE_IMPORT_ERROR)

            suite = unittest.defaultTestLoader.loadTestsFromTestCase(
                isolated_mod.TestProofGateG90G93CloudRunSarifBridge
            )
            result = unittest.TextTestRunner(stream=io.StringIO(), verbosity=0).run(suite)
            self.assertEqual(result.testsRun, 8)
            self.assertEqual(len(result.errors), 0)
            self.assertEqual(len(result.failures), 0)
            self.assertEqual(len(result.skipped), 8)
        finally:
            if finder in sys.meta_path:
                sys.meta_path.remove(finder)
            sys.modules.update(saved)


if __name__ == "__main__":
    unittest.main()
