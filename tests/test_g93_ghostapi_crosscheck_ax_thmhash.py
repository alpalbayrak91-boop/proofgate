# SPDX-License-Identifier: MIT
"""Unittest and pytest verification suite for ProofGate G93 (zero chr(36)).

Guards optional G93 imports with try/except ModuleNotFoundError + unittest.skipIf
so stdlib unittest discover and pytest --collect-only never fail with
ModuleNotFoundError, never run tests twice via bare top-level def shadows, and
never mask missing dependencies as fake passes.
"""
from __future__ import annotations

import asyncio
import importlib.abc
import io
import json
import sys
import types
import unittest
from pathlib import Path
from typing import Any, Optional, Sequence

_ROOT = Path(__file__).resolve().parents[1]
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

_G93_IMPORT_ERROR: Optional[str] = None
try:
    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import (
        CrossCheckStep,
        audit_ax_cafes_context_health,
        audit_crosscheck_tropical_cert,
        audit_ghostapi_bidirectional_contract,
        canonical_theorem_ast_hash,
        detect_binder_permutation_duplicates,
        g93_pure_ast_6ring_gate,
        run_g93_full_audit,
        schur_psd_vendi_diversity,
        verify_pure_ast_zero_call,
    )
    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_router import (
        evaluate_g93_payload,
        g93_asgi_app,
    )
except ModuleNotFoundError as _exc_pkg:
    try:
        from g93_ghostapi_crosscheck_ax_thmhash_gate import (  # type: ignore[no-redef]
            CrossCheckStep,
            audit_ax_cafes_context_health,
            audit_crosscheck_tropical_cert,
            audit_ghostapi_bidirectional_contract,
            canonical_theorem_ast_hash,
            detect_binder_permutation_duplicates,
            g93_pure_ast_6ring_gate,
            run_g93_full_audit,
            schur_psd_vendi_diversity,
            verify_pure_ast_zero_call,
        )
        from g93_ghostapi_crosscheck_ax_thmhash_router import (  # type: ignore[no-redef]
            evaluate_g93_payload,
            g93_asgi_app,
        )
    except ModuleNotFoundError as _exc_root:
        _G93_IMPORT_ERROR = f"{type(_exc_pkg).__name__}: {_exc_pkg}; fallback: {_exc_root}"


@unittest.skipIf(
    _G93_IMPORT_ERROR is not None,
    f"Optional ProofGate G93 modules unavailable: {_G93_IMPORT_ERROR}",
)
class TestG93GhostApiCrossCheckAxThmHash(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_6ring_bounds(self) -> None:
        audit = verify_pure_ast_zero_call(g93_pure_ast_6ring_gate)
        self.assertIs(audit["passed"], True)
        self.assertEqual(audit["co_names"], [])
        self.assertEqual(g93_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60), 7400)
        self.assertEqual(g93_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80), 33800)
        self.assertEqual(g93_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100), 69800)
        self.assertEqual(g93_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80), -37500)
        self.assertEqual(g93_pure_ast_6ring_gate(80.5, 80, 80, 80, 80, 80), -33500)
        self.assertEqual(g93_pure_ast_6ring_gate(101, 80, 80, 80, 80, 80), -33500)
        self.assertEqual(g93_pure_ast_6ring_gate(59, 100, 100, 100, 100, 100), -29800)
        h01 = (
            g93_pure_ast_6ring_gate(71, 71, 70, 70, 70, 70)
            - g93_pure_ast_6ring_gate(71, 70, 70, 70, 70, 70)
            - g93_pure_ast_6ring_gate(70, 71, 70, 70, 70, 70)
            + g93_pure_ast_6ring_gate(70, 70, 70, 70, 70, 70)
        )
        self.assertEqual(h01, 2)

    def test_02_ghostapi_bidirectional_contract_and_disagreement(self) -> None:
        clean_src = "from sdk.v2 import new_client\nres = new_client.send_batch(items)\n"
        ok = audit_ghostapi_bidirectional_contract(
            candidate_source=clean_src,
            required_target_symbols=["sdk.v2.new_client", "new_client.send_batch"],
            forbidden_legacy_symbols=["legacy_send", "sdk.v1.old_client"],
            hidden_tests_passed=8,
            hidden_tests_total=8,
        )
        self.assertIs(ok.contract_passed, True)
        self.assertEqual(ok.score, 100)
        self.assertIs(ok.symbolic_behavioral_disagreement, False)

        disagree = audit_ghostapi_bidirectional_contract(
            candidate_source=clean_src,
            required_target_symbols=["sdk.v2.new_client"],
            forbidden_legacy_symbols=["legacy_send"],
            hidden_tests_passed=6,
            hidden_tests_total=8,
        )
        self.assertIs(disagree.contract_passed, False)
        self.assertIs(disagree.symbolic_behavioral_disagreement, True)
        self.assertLess(disagree.score, 60)

        legacy_leak = "from sdk.v2 import new_client\nlegacy_send(x)\n"
        bad = audit_ghostapi_bidirectional_contract(
            candidate_source=legacy_leak,
            required_target_symbols=["sdk.v2.new_client"],
            forbidden_legacy_symbols=["legacy_send"],
            hidden_tests_passed=8,
            hidden_tests_total=8,
        )
        self.assertIs(bad.contract_passed, False)
        self.assertEqual(bad.forbidden_present, ("legacy_send",))
        self.assertLess(bad.score, 60)

    def test_03_crosscheck_tropical_cert_valid_and_invalid(self) -> None:
        steps = [
            CrossCheckStep("loop_init", 100, 80, 20, (1, 0), False),
            CrossCheckStep("loop_body", 80, 45, 35, (2, 1), False),
        ]
        ok = audit_crosscheck_tropical_cert(steps, branch_costs=[15, 25], budget_limit=100)
        self.assertIs(ok.certified, True)
        self.assertEqual(ok.tropical_max_branch, 25)
        self.assertEqual(ok.total_cost_bound, 80)
        self.assertGreaterEqual(ok.score, 80)

        bad_steps = [
            CrossCheckStep("bad_farkas", 50, 40, 10, (-1, 2), False),
            CrossCheckStep("bad_alloc", 40, 30, 10, (1,), True),
        ]
        bad = audit_crosscheck_tropical_cert(bad_steps, branch_costs=[10], budget_limit=100)
        self.assertIs(bad.certified, False)
        self.assertLess(bad.score, 60)

    def test_04_ax_cafes_security_hard_gate_and_bloat(self) -> None:
        ok = audit_ax_cafes_context_health(5, 4, 5, 4, True, 1100, 1000)
        self.assertEqual(ok.score, 90)

        sec_fail = audit_ax_cafes_context_health(5, 5, 5, 5, False, 1000, 1000)
        self.assertEqual(sec_fail.score, 0)

        bloated = audit_ax_cafes_context_health(4, 4, 4, 4, True, 1950, 1000)
        self.assertLess(bloated.score, 60)

    def test_05_theorem_hash_modulo_binder_permutation_and_currying(self) -> None:
        h1 = canonical_theorem_ast_hash("(x : Nat) (y : Int) : x + y = y + x")
        h2 = canonical_theorem_ast_hash("(b : Int) (a : Nat) : a + b = b + a")
        self.assertEqual(h1, h2)

        res = detect_binder_permutation_duplicates(
            {
                "thm_a": "(x : Nat) (y : Int) : x + y = y + x",
                "thm_b": "(b : Int) (a : Nat) : a + b = b + a",
                "thm_c": "(n : Nat) : n <= n + 1",
            }
        )
        self.assertEqual(res.total_items, 3)
        self.assertEqual(res.unique_canonical_hashes, 2)
        self.assertEqual(res.duplicate_clusters, (("thm_a", "thm_b"),))

    def test_06_schur_psd_vendi_vs_clones_and_orthogonal(self) -> None:
        clones = [[1.0, 0.0, 0.0, 0.0, 0.0, 0.0]] * 6
        v_clone = schur_psd_vendi_diversity(clones)
        self.assertIs(v_clone.is_psd, True)
        self.assertLess(abs(v_clone.vs_1 - 1.0), 1e-6)
        self.assertLess(v_clone.score, 60)

        ortho = [
            [1.0 if i == j else 0.0 for j in range(6)]
            for i in range(6)
        ]
        v_ortho = schur_psd_vendi_diversity(ortho)
        self.assertIs(v_ortho.is_psd, True)
        self.assertGreaterEqual(v_ortho.min_eigenvalue, 0.0)
        self.assertGreaterEqual(v_ortho.vs_1, 3.5)
        self.assertGreaterEqual(v_ortho.vs_2, 3.0)
        self.assertGreaterEqual(v_ortho.score, 70)

    def test_07_full_audit_and_asgi_endpoints(self) -> None:
        payload = {
            "candidate_source": "from api.v2 import fetch_rows\nrows = fetch_rows(limit=10)\n",
            "required_target_symbols": ["api.v2.fetch_rows", "fetch_rows"],
            "forbidden_legacy_symbols": ["api.v1.old_fetch"],
            "hidden_tests_passed": 6,
            "hidden_tests_total": 6,
            "crosscheck_steps": [
                {
                    "step_id": "s1",
                    "potential_before": 100,
                    "potential_after": 70,
                    "step_cost": 30,
                    "farkas_multipliers": [1, 2],
                    "allocates_or_throws": False,
                }
            ],
            "crosscheck_branch_costs": [10, 20],
            "crosscheck_budget_limit": 100,
            "ax_clarity": 5,
            "ax_actionability": 4,
            "ax_fidelity": 5,
            "ax_efficiency": 5,
            "ax_security_passed": True,
            "ax_tokens_used": 1050,
            "ax_baseline_tokens": 1000,
            "theorem_signatures": {
                "t1": "(x : Nat) : x = x",
                "t2": "(x : Nat) (y : Nat) : x + y = y + x",
                "t3": "(n : Int) : n - n = 0",
            },
            "candidate_vectors": [
                [1.0 if i == j else 0.0 for j in range(6)]
                for i in range(6)
            ],
            "lean_integrity_score": 100,
        }
        direct_args = dict(payload)
        direct_args["crosscheck_steps"] = [CrossCheckStep("s1", 100, 70, 30, (1, 2), False)]
        full_rep = run_g93_full_audit(**direct_args)
        self.assertIs(full_rep["certified"], True)

        status, data = evaluate_g93_payload(payload)
        self.assertEqual(status, 200)
        self.assertIs(data["certified"], True)
        self.assertGreaterEqual(data["gate_bps"], 30000)

        async def _run_asgi(method: str, path: str, body: bytes = b"") -> tuple[int, Any]:
            sent = []
            delivered = False

            async def receive() -> dict[str, Any]:
                nonlocal delivered
                if not delivered:
                    delivered = True
                    return {"type": "http.request", "body": body, "more_body": False}
                return {"type": "http.request", "body": b"", "more_body": False}

            async def send(msg: dict[str, Any]) -> None:
                sent.append(msg)

            await g93_asgi_app({"type": "http", "method": method, "path": path}, receive, send)
            return int(sent[0]["status"]), json.loads(sent[1]["body"].decode("utf-8"))

        h_status, h_body = asyncio.run(_run_asgi("GET", "/v1/health/g93"))
        self.assertEqual(h_status, 200)
        self.assertEqual(h_body["gate"], "ProofGate-G93")

        a_status, a_body = asyncio.run(
            _run_asgi("POST", "/v1/audit/g93", json.dumps(payload).encode("utf-8"))
        )
        self.assertEqual(a_status, 200)
        self.assertIs(a_body["certified"], True)

    def test_08_zero_chr36_in_g93_artifacts(self) -> None:
        gate_candidates = (
            _ROOT / "proofgate" / "g93_ghostapi_crosscheck_ax_thmhash_gate.py",
            _ROOT / "g93_ghostapi_crosscheck_ax_thmhash_gate.py",
        )
        router_candidates = (
            _ROOT / "proofgate" / "g93_ghostapi_crosscheck_ax_thmhash_router.py",
            _ROOT / "g93_ghostapi_crosscheck_ax_thmhash_router.py",
        )
        gate_path = next((p for p in gate_candidates if p.is_file()), gate_candidates[0])
        router_path = next((p for p in router_candidates if p.is_file()), router_candidates[0])
        files = [
            gate_path,
            router_path,
            _ROOT / "tests" / "test_g93_ghostapi_crosscheck_ax_thmhash.py",
            _ROOT / "formal" / "ProofGateG93GhostApiCrossCheckSoundness.lean",
        ]
        for p in files:
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"chr(36) found in {p}")


class _BlockOptionalModulesFinder(importlib.abc.MetaPathFinder):
    def __init__(self, prefixes: Sequence[str]) -> None:
        self._prefixes = tuple(prefixes)

    def find_spec(self, fullname: str, path: Any, target: Any = None) -> Any:
        if any(fullname == p or fullname.startswith(p + ".") for p in self._prefixes):
            raise ModuleNotFoundError(f"Simulated missing optional module: {fullname}")
        return None


class TestG93OptionalImportSkipGuard(unittest.TestCase):
    def test_09_missing_g93_modules_skip_cleanly_without_loader_crash_or_fake_pass(self) -> None:
        blocked_prefixes = (
            "proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate",
            "proofgate.g93_ghostapi_crosscheck_ax_thmhash_router",
            "g93_ghostapi_crosscheck_ax_thmhash_gate",
            "g93_ghostapi_crosscheck_ax_thmhash_router",
        )
        finder = _BlockOptionalModulesFinder(blocked_prefixes)
        saved_mods = {k: sys.modules.pop(k) for k in list(sys.modules) if k in blocked_prefixes}
        sys.meta_path.insert(0, finder)
        try:
            src = Path(__file__).read_text(encoding="utf-8")
            isolated_mod = types.ModuleType("_isolated_test_g93_missing")
            isolated_mod.__file__ = str(Path(__file__).resolve())
            exec(compile(src, str(Path(__file__).resolve()), "exec"), isolated_mod.__dict__)
            self.assertIsNotNone(isolated_mod._G93_IMPORT_ERROR)

            suite = unittest.defaultTestLoader.loadTestsFromTestCase(
                isolated_mod.TestG93GhostApiCrossCheckAxThmHash
            )
            result = unittest.TextTestRunner(stream=io.StringIO(), verbosity=0).run(suite)
            self.assertEqual(result.testsRun, 8)
            self.assertEqual(len(result.errors), 0)
            self.assertEqual(len(result.failures), 0)
            self.assertEqual(len(result.skipped), 8)
        finally:
            if finder in sys.meta_path:
                sys.meta_path.remove(finder)
            sys.modules.update(saved_mods)


if __name__ == "__main__":
    unittest.main()
