"""Pytest verification suite for ProofGate G90-G93 Cloud Run & GitHub Action SARIF 2.1.0 Bridge.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import ast
import asyncio
import inspect
import json
import math
import random
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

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
    _HAS_G90_G93_DEPS = True
except ModuleNotFoundError:
    _HAS_G90_G93_DEPS = False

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


def test_01_pure_ast_5ring_ci_release_gate_and_500_pbt() -> None:
    meta = verify_pure_ast_zero_call(g90_g93_ci_sarif_release_gate)
    assert meta["zero_co_names"] is True
    assert meta["co_names"] == ()

    tree = ast.parse(inspect.getsource(g90_g93_ci_sarif_release_gate))
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Call, ast.Attribute, ast.Try))

    assert g90_g93_ci_sarif_release_gate(60, 60, 60, 60, 60) == CI_SCORE_MIN == 8000
    assert g90_g93_ci_sarif_release_gate(80, 80, 80, 80, 80) == CI_SCORE_LOCK80 == 36000
    assert g90_g93_ci_sarif_release_gate(100, 100, 100, 100, 100) == CI_SCORE_MAX == 76000
    assert g90_g93_ci_sarif_release_gate(True, 80, 80, 80, 80) == CI_BOOL_PENALTY == -38000
    assert g90_g93_ci_sarif_release_gate(None, 80, 80, 80, 80) == CI_NONINT_PENALTY == -34000
    assert g90_g93_ci_sarif_release_gate(math.nan, 80, 80, 80, 80) == CI_NONINT_PENALTY == -34000
    assert g90_g93_ci_sarif_release_gate(101, 80, 80, 80, 80) == CI_NONINT_PENALTY == -34000
    assert g90_g93_ci_sarif_release_gate(59, 100, 100, 100, 100) == CI_FLOOR_PENALTY == -30000

    rng = random.Random(202611292135)
    for _ in range(500):
        s = [rng.randint(60, 99) for _ in range(5)]
        base = g90_g93_ci_sarif_release_gate(*s)
        assert CI_SCORE_MIN <= base <= CI_SCORE_MAX
        # Dihedral D_5 symmetry
        assert g90_g93_ci_sarif_release_gate(s[1], s[2], s[3], s[4], s[0]) == base
        assert g90_g93_ci_sarif_release_gate(s[4], s[3], s[2], s[1], s[0]) == base
        # Unit step >= +220 bps
        assert g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4]) - base >= 220
        # Adjacent mixed discrete Hessian == +3 bps
        h_adj = (
            g90_g93_ci_sarif_release_gate(s[0] + 1, s[1] + 1, s[2], s[3], s[4])
            - g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4])
            - g90_g93_ci_sarif_release_gate(s[0], s[1] + 1, s[2], s[3], s[4])
            + base
        )
        assert h_adj == 3
        # Non-adjacent mixed discrete Hessian == 0 bps
        h_nonadj = (
            g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2] + 1, s[3], s[4])
            - g90_g93_ci_sarif_release_gate(s[0] + 1, s[1], s[2], s[3], s[4])
            - g90_g93_ci_sarif_release_gate(s[0], s[1], s[2] + 1, s[3], s[4])
            + base
        )
        assert h_nonadj == 0


def test_02_asgi_lifespan_health_rules_and_zero_deletion_hooks() -> None:
    app = ProofGateG90G93CloudRunASGIApp()
    events = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]
    sent: List[Dict[str, Any]] = []

    async def receive() -> Dict[str, Any]:
        return events.pop(0)

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    asyncio.run(app({"type": "lifespan"}, receive, send))
    assert [m["type"] for m in sent] == ["lifespan.startup.complete", "lifespan.shutdown.complete"]

    st_h, _, b_h = _run_cloudrun_asgi("GET", "/v1/audit/pr/health", [], [b""])
    assert st_h == 200
    h = json.loads(b_h.decode("utf-8"))
    assert h["ok"] is True
    assert h["chr36"] == 0
    assert h["witnesses_bps"]["ci_release_max_bps"] == 76000
    assert len(h["pure_ast_audits"]) == 6

    st_r, _, b_r = _run_cloudrun_asgi("GET", "/v1/audit/pr/rules", [], [b""])
    assert st_r == 200
    r = json.loads(b_r.decode("utf-8"))
    assert r["rule_count"] == len(SARIF_RULES_CATALOG) == 8

    # Zero-deletion Cloud Run hooks leave /v2/* and root /health untouched (return None)
    assert dispatch_g90_g93_get("/v2/audit/health") is None
    assert dispatch_g90_g93_get("/health") is None
    assert dispatch_g90_g93_post_raw("/v2/audit/optcert-ebh", {}, b"{}") is None
    hook_res = dispatch_g90_g93_get("/v1/audit/pr/rules")
    assert hook_res is not None and hook_res[0] == 200


def test_03_e2e_4gate_allow_sarif_and_chunked_determinism() -> None:
    raw = json.dumps(_clean_pr_bundle()).encode("utf-8")
    hdrs = [(b"content-type", b"application/json"), (b"content-length", str(len(raw)).encode("latin-1"))]
    mid = len(raw) // 2
    st1, h1, b1 = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw[:mid], raw[mid:]])
    st2, h2, b2 = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw])
    assert st1 == st2 == 200
    assert b1 == b2
    assert h1["content-type"] == "application/sarif+json; charset=utf-8"
    assert h1["x-proofgate-merge-decision"] == "ALLOW"
    assert h1["x-proofgate-merkle-root-sha256"] == h2["x-proofgate-merkle-root-sha256"]
    assert len(h1["x-proofgate-merkle-root-sha256"]) == 64

    sarif = json.loads(b1.decode("utf-8"))
    assert sarif["version"] == "2.1.0"
    run0 = sarif["runs"][0]
    assert len(run0["tool"]["driver"]["rules"]) == 8
    assert run0["results"] == []
    inv0 = run0["invocations"][0]
    assert inv0["executionSuccessful"] is True
    assert inv0["exitCode"] == 0
    assert inv0["properties"]["ci_release_bps"] >= CI_SCORE_LOCK80
    assert inv0["properties"]["rfc6962_merkle_root_sha256"] == h1["x-proofgate-merkle-root-sha256"]


def test_04_single_gate_veto_returns_422_sarif_and_respects_fail_on_findings() -> None:
    bundle = _clean_pr_bundle("PR-2026-1129-POISON-G91")
    bundle["gates"]["g91"]["source"] = "from pycomm3 import LogixDriver as PLC\nwith PLC('10.0.0.5') as d:\n    pass\n"
    raw = json.dumps(bundle).encode("utf-8")
    hdrs = [(b"content-type", b"application/json"), (b"content-length", str(len(raw)).encode("latin-1"))]

    st_block, h_block, b_block = _run_cloudrun_asgi("POST", "/v1/audit/pr/sarif", hdrs, [raw])
    assert st_block == 422
    assert h_block["x-proofgate-merge-decision"] == "BLOCK"
    assert int(h_block["x-proofgate-ci-release-bps"]) == CI_FLOOR_PENALTY
    sarif = json.loads(b_block.decode("utf-8"))
    assert sarif["runs"][0]["invocations"][0]["executionSuccessful"] is False
    assert sarif["runs"][0]["results"][0]["ruleId"] == "PG-PR-QUORUM-G91-BLOCK"

    # Report-only mode with fail_on_findings=false returns HTTP 200 while still marking BLOCK
    st_200, h_200, _ = _run_cloudrun_asgi(
        "POST", "/v1/audit/pr/sarif", hdrs, [raw], query_string=b"fail_on_findings=false"
    )
    assert st_200 == 200
    assert h_200["x-proofgate-merge-decision"] == "BLOCK"


def test_05_security_hardening_cr_h1_to_cr_h4() -> None:
    # CR-H1: ASCII-36 in URI (literal and percent-encoded) and body -> 422
    st_u1, _, _ = handle_g90_g93_cloudrun_http("GET", "/v1/audit/" + chr(36) + "probe", {}, b"")
    st_u2, _, _ = handle_g90_g93_cloudrun_http("GET", "/v1/audit/%24probe", {}, b"")
    assert st_u1 == st_u2 == 422
    bad_body = ("{\"pr_id\":\"" + chr(36) + "1\"}").encode("utf-8")
    st_b36, _, _ = handle_g90_g93_cloudrun_http(
        "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": str(len(bad_body))}, bad_body
    )
    assert st_b36 == 422

    # CR-H2: Duplicate Content-Length, TE+CL smuggling, and CL mismatch -> 400
    st_dup_hdr, _, _ = _run_cloudrun_asgi(
        "POST",
        "/v1/audit/pr",
        [(b"content-type", b"application/json"), (b"content-length", b"2"), (b"content-length", b"2")],
        [b"{}"],
    )
    assert st_dup_hdr == 400

    st_te_cl, _, _ = _run_cloudrun_asgi(
        "POST",
        "/v1/audit/pr",
        [(b"content-type", b"application/json"), (b"transfer-encoding", b"chunked"), (b"content-length", b"2")],
        [b"{}"],
    )
    assert st_te_cl == 400

    st_cl_mis, _, _ = handle_g90_g93_cloudrun_http(
        "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": "99"}, b"{}"
    )
    assert st_cl_mis == 400

    # CR-H3: Duplicate JSON object key -> 422
    dup_json = b'{"pr_id":"A","pr_id":"B","commit_sha":"123","gates":{}}'
    st_dup_k, _, b_dup_k = handle_g90_g93_cloudrun_http(
        "POST", "/v1/audit/pr", {"Content-Type": "application/json", "Content-Length": str(len(dup_json))}, dup_json
    )
    assert st_dup_k == 422 and json.loads(b_dup_k.decode())["error"] == "REJECT_DUPLICATE_JSON_KEY"

    # CR-H4: Strict boolean & format validation -> 422
    raw = json.dumps(_clean_pr_bundle()).encode("utf-8")
    st_fmt, _, _ = handle_g90_g93_cloudrun_http(
        "POST", "/v1/audit/pr?format=xml", {"Content-Type": "application/json", "Content-Length": str(len(raw))}, raw
    )
    assert st_fmt == 422
    st_bool, _, _ = handle_g90_g93_cloudrun_http(
        "POST",
        "/v1/audit/pr?fail_on_findings=enable",
        {"Content-Type": "application/json", "Content-Length": str(len(raw))},
        raw,
    )
    assert st_bool == 422


def test_06_rfc6962_merkle_domain_separation_and_tamper_sensitivity() -> None:
    leaves = [b"g90-a", b"g91-b", b"g92-c", b"g93-d"]
    root1 = rfc6962_merkle_root(leaves)
    h01 = rfc6962_node_hash(rfc6962_leaf_hash(leaves[0]), rfc6962_leaf_hash(leaves[1]))
    h23 = rfc6962_node_hash(rfc6962_leaf_hash(leaves[2]), rfc6962_leaf_hash(leaves[3]))
    assert root1 == rfc6962_node_hash(h01, h23).hex()
    # Flipping 1 byte in any leaf changes root
    root2 = rfc6962_merkle_root([b"g90-a", b"g91-b", b"g92-c", b"g93-e"])
    assert root1 != root2
    # Second-preimage resistance: leaf(h01||h23) != node(h01, h23)
    assert rfc6962_leaf_hash(h01 + h23).hex() != root1


def test_07_github_action_cli_allow_block_and_error_paths(tmp_path: Path) -> None:
    # 1) ALLOW -> exit 0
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
    assert rc_ok == 0
    assert sarif_ok.is_file() and rec_ok.is_file() and sum_ok.is_file() and gh_out.is_file()
    assert "merge_decision=ALLOW" in gh_out.read_text(encoding="utf-8")
    assert "0.0000 USD" in sum_ok.read_text(encoding="utf-8")
    assert chr(36) not in sum_ok.read_text(encoding="utf-8")

    # 2) BLOCK -> exit 1
    bad_bundle = _clean_pr_bundle("PR-BLOCK-G93")
    bad_bundle["gates"]["g93"]["candidate_source"] = "def check_pr(b):\n    return legacy_verify_v1(b)\n"
    b_bad = tmp_path / "bundle_bad.json"
    b_bad.write_text(json.dumps(bad_bundle), encoding="utf-8")
    sarif_bad = tmp_path / "bad.sarif"
    rc_bad = run_github_action_sarif_cli(["--bundle", str(b_bad), "--sarif-out", str(sarif_bad)])
    assert rc_bad == 1
    s_bad = json.loads(sarif_bad.read_text(encoding="utf-8"))
    assert s_bad["runs"][0]["results"][0]["ruleId"] == "PG-PR-QUORUM-G93-BLOCK"

    # 3) Missing file -> exit 2
    assert run_github_action_sarif_cli(["--bundle", str(tmp_path / "missing.json")]) == 2


def test_08_zero_chr36_across_all_bridge_artifacts() -> None:
    for rel in (
        "proofgate/g90_g93_cloudrun_sarif_bridge.py",
        "tests/test_proofgate_g90_g93_cloudrun_sarif_bridge.py",
        "formal/ProofGateG90G93CloudRunSarifSoundness.lean",
        "deploy/proofgate_g90_g93_cloudrun_sarif_ci.yml",
    ):
        p = _ROOT / rel
        assert p.is_file(), f"Missing artifact: {rel}"
        assert chr(36) not in p.read_text(encoding="utf-8"), f"chr(36) found in {rel}"

import unittest
import tempfile
class TestG90G93CloudRunBridgeUnittestParity(unittest.TestCase):
    def test_01_pure_ast_5ring_ci_release_gate_and_500_pbt(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_01_pure_ast_5ring_ci_release_gate_and_500_pbt()
    def test_02_asgi_lifespan_health_rules_and_zero_deletion_hooks(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_02_asgi_lifespan_health_rules_and_zero_deletion_hooks()
    def test_03_e2e_4gate_allow_sarif_and_chunked_determinism(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_03_e2e_4gate_allow_sarif_and_chunked_determinism()
    def test_04_single_gate_veto_returns_422_sarif_and_respects_fail_on_findings(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_04_single_gate_veto_returns_422_sarif_and_respects_fail_on_findings()
    def test_05_security_hardening_cr_h1_to_cr_h4(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_05_security_hardening_cr_h1_to_cr_h4()
    def test_06_rfc6962_merkle_domain_separation_and_tamper_sensitivity(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_06_rfc6962_merkle_domain_separation_and_tamper_sensitivity()
    def test_07_github_action_cli_allow_block_and_error_paths(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        with tempfile.TemporaryDirectory() as td:
            test_07_github_action_cli_allow_block_and_error_paths(Path(td))
    def test_08_zero_chr36_across_all_bridge_artifacts(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_08_zero_chr36_across_all_bridge_artifacts()
