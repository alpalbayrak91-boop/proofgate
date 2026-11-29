"""Regression, CLI (`check-g83-mixgreedy-splice`), GitHub Action Runner, Hardened SARIF v2.1.0,
Cloud Run HTTP (`/v1/audit/g83`), D1..D6 closure, and Lean 4.36.0 SHA-256 parity tests for ProofGate G83 v2.0.0."""
from __future__ import annotations

from contextlib import redirect_stdout
from fractions import Fraction
import hashlib
import io
import json
import os
import pathlib
import re
import tempfile
import unittest
from unittest.mock import patch

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.g83_mixgreedy_unbiased_vendi_splice_gate import (
    FORMAL_SOUNDNESS_G83_LEAN_PATH,
    FORMAL_SOUNDNESS_G83_LEAN_SHA256,
    G83_RULE_CATALOG,
    MODULE_VERSION_G83,
    CandidateRollout,
    SpliceOption,
    audit_g83_mixgreedy_splice_pool,
    build_g83_adversarial_demo_bundle,
    build_g83_all_fail_splice_demo_bundle,
    build_g83_sarif_v210,
    build_g83_selftest_bundle,
    export_g83_sarif_v210,
    extract_ast_fingerprint,
    handle_g83_http,
    mixture_greedy_select_weights,
    normalize_g83_sarif_uri,
    proofgate_g83_v2_6ring_gate_bps,
    run_g83_benchmark,
    run_g83_self_test,
    splice_all_fail_group,
    strict_json_loads_g83,
    vendi_score_ord2_empirical,
    vendi_score_ord2_exact_pair,
    vendi_score_ord2_unbiased,
    vendi_score_ord2_unbiased_with_raw,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestProofGateG83MixGreedySpliceCliSarif(unittest.TestCase):
    def test_01_exact_rational_and_scale_invariant_unbiased_vendi(self) -> None:
        for n in range(2, 9):
            max_s = n * (n - 1)
            for s_num in (1, max_s // 2, max_s - 1):
                if 0 < s_num < max_s:
                    emp, unb = vendi_score_ord2_exact_pair(n, Fraction(s_num, 1))
                    self.assertIsNotNone(unb)
                    assert unb is not None
                    self.assertGreater(unb, emp)
                    self.assertGreater(emp, Fraction(1, 1))
                    self.assertLess(emp, Fraction(n, 1))

        for n in range(2, 9):
            emp_c, unb_c = vendi_score_ord2_exact_pair(n, Fraction(n * (n - 1), 1))
            self.assertEqual(emp_c, Fraction(1, 1))
            self.assertEqual(unb_c, Fraction(1, 1))

        base = [[1.0, 0.25, 0.10], [0.25, 1.0, 0.20], [0.10, 0.20, 1.0]]
        scaled = [[6.5 * x for x in row] for row in base]
        self.assertAlmostEqual(vendi_score_ord2_empirical(base), vendi_score_ord2_empirical(scaled), places=11)
        u1, g1 = vendi_score_ord2_unbiased(base)
        u2, g2 = vendi_score_ord2_unbiased(scaled)
        self.assertAlmostEqual(u1, u2, places=11)
        self.assertAlmostEqual(g1, g2, places=11)
        self.assertGreater(g1, 0.0)

    def test_02_d4_pool_capped_monotonicity_near_orthogonality(self) -> None:
        gram_ortho = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
        gram_tiny_sim = [[1.0, 0.01, 0.0], [0.01, 1.0, 0.0], [0.0, 0.0, 1.0]]
        u_ortho, _, raw_ortho = vendi_score_ord2_unbiased_with_raw(gram_ortho, cap_at_n=True)
        u_tiny, _, raw_tiny = vendi_score_ord2_unbiased_with_raw(gram_tiny_sim, cap_at_n=True)
        self.assertEqual(u_ortho, 3.0)
        self.assertIsNone(raw_ortho)
        self.assertLessEqual(u_tiny, u_ortho)
        self.assertEqual(u_tiny, 3.0)
        assert raw_tiny is not None
        self.assertGreater(raw_tiny, 1_000.0)

    def test_03_d2_alpha_normalizer_if_true_lambda_and_except_closures(self) -> None:
        s_clean = "def f(a):\n  return a + 1\n"
        s_if_true = "def g(b):\n  'doc'\n  assert True\n  if True:\n    return b + 1\n"
        s_if_false_else = "def h(c):\n  if False:\n    return 999\n  else:\n    return c + 1\n"
        fp_clean = extract_ast_fingerprint(s_clean)
        self.assertEqual(fp_clean.canonical_hash, extract_ast_fingerprint(s_if_true).canonical_hash)
        self.assertEqual(fp_clean.canonical_hash, extract_ast_fingerprint(s_if_false_else).canonical_hash)

        s_lam1 = "def f(xs):\n  return list(map(lambda x: x * x, xs))\n"
        s_lam2 = "def g(ys):\n  return list(map(lambda z: z * z, ys))\n"
        self.assertEqual(extract_ast_fingerprint(s_lam1).canonical_hash, extract_ast_fingerprint(s_lam2).canonical_hash)

        s_exc1 = "def f(x):\n  try:\n    return int(x)\n  except ValueError as err_a:\n    return 0\n"
        s_exc2 = "def g(y):\n  try:\n    return int(y)\n  except ValueError as err_b:\n    return 0\n"
        self.assertEqual(extract_ast_fingerprint(s_exc1).canonical_hash, extract_ast_fingerprint(s_exc2).canonical_hash)

    def test_04_d3_stub_and_syntax_error_orthogonal_mirage_blocked(self) -> None:
        rollouts = [
            CandidateRollout("r1", "arm_alpha", "def f(xs):\n  t = 0\n  for x in xs:\n    t += x * x\n  return t\n", True),
            CandidateRollout("r2", "arm_alpha", "def g(ys):\n  s = 0\n  for v in ys:\n    s += v * v\n  return s\n", True),
            CandidateRollout("r3_stub", "arm_beta", "def stub(xs):\n  pass\n", True),
            CandidateRollout("r4_syn", "arm_gamma", "def broken(:\n", True),
        ]
        mix = mixture_greedy_select_weights(rollouts)
        self.assertEqual(mix.active_arm_count, 1)
        self.assertEqual(mix.best_single_arm_id, "arm_alpha")

        rep = audit_g83_mixgreedy_splice_pool(rollouts, min_active_arms=2)
        self.assertEqual(rep.verdict, "REJECT")
        self.assertEqual(rep.stub_or_syntax_error_count, 2)
        rules = {f.rule_id for f in rep.findings}
        self.assertIn("PG-G83-SYNTAX-OR-STUB-ROLLOUT", rules)
        self.assertIn("PG-G83-MIXTURE-COLLAPSE", rules)

    def test_05_d5_splice_provenance_and_invalid_counts_rejected(self) -> None:
        failed = [
            CandidateRollout("f1", "arm_a", "def f(xs):\n  t = 0\n  for x in xs:\n    t -= x\n  return t\n", False),
        ]
        opts = [
            SpliceOption("o_valid", "f1", 4, "def f(xs):\n  t = 0\n  for x in xs:\n    t += x\n  return t\n", 3, 4),
            SpliceOption("o_over1", "f1", 4, "def f(xs):\n  return sum([x for x in xs])\n", 9, 4),
            SpliceOption("o_orphan", "unknown_parent", 4, "def f(xs):\n  return sum([x for x in xs])\n", 2, 4),
            SpliceOption("o_badline", "f1", 999, "def f(xs):\n  return sum([x for x in xs])\n", 2, 4),
            SpliceOption("o_bool", "f1", 4, "def f(xs):\n  return sum([x for x in xs])\n", True, 4),  # type: ignore[arg-type]
            SpliceOption("o_zero", "f1", 4, "def f(xs):\n  return 0\n", 0, 4),
        ]
        rep = splice_all_fail_group(failed, opts)
        self.assertEqual(len(rep.accepted_options), 1)
        self.assertEqual(rep.accepted_options[0]["option_id"], "o_valid")
        self.assertEqual(rep.filtered_invalid_option_count, 4)
        self.assertEqual(rep.filtered_zero_return_count, 1)

        pool_rep = audit_g83_mixgreedy_splice_pool(failed, splice_options=opts)
        self.assertEqual(pool_rep.verdict, "RECOVERABLE_SPLICE")
        rules = {f.rule_id for f in pool_rep.findings}
        self.assertIn("PG-G83-SPLICE-INVALID-OPTION", rules)
        self.assertIn("PG-G83-ALL-FAIL-SPLICE-NEEDED", rules)

    def test_06_d1_sarif_v210_hardened_schema_rule_index_and_uri_hygiene(self) -> None:
        for bad in ("", "/etc/passwd", "../../secret.py", "pool://g83/x", "javascript:alert(1)", "a\nb.py"):
            _, err = normalize_g83_sarif_uri(bad, strict_check=True)
            self.assertIsNotNone(err, bad)

        adv = build_g83_adversarial_demo_bundle()
        rep = audit_g83_mixgreedy_splice_pool(
            [CandidateRollout(**r) for r in adv["rollouts"]],
            min_active_arms=2,
        )
        sarif = export_g83_sarif_v210(rep, artifact_uri="pool://g83/../../evil path.json")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(build_g83_sarif_v210(rep)["version"], "2.1.0")
        self.assertNotIn(chr(36), json.dumps(sarif))

        run0 = sarif["runs"][0]
        rules = run0["tool"]["driver"]["rules"]
        self.assertEqual(len(rules), len(G83_RULE_CATALOG))
        self.assertEqual(run0["columnKind"], "utf16CodeUnits")
        self.assertGreaterEqual(len(run0["results"]), 4)
        for res in run0["results"]:
            ridx = res["ruleIndex"]
            self.assertEqual(rules[ridx]["id"], res["ruleId"])
            uri = res["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertNotIn("..", uri)
            self.assertNotIn("://", uri)
            self.assertNotIn(" ", uri)
            self.assertIn("proofgateSha256", res["partialFingerprints"])

    def test_07_d6_formal_lean436_sha256_parity_and_zero_classical_hygiene(self) -> None:
        lean_file = REPO_ROOT / FORMAL_SOUNDNESS_G83_LEAN_PATH
        self.assertTrue(lean_file.is_file(), f"Missing Lean file: {lean_file}")
        raw = lean_file.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), FORMAL_SOUNDNESS_G83_LEAN_SHA256)
        self.assertNotIn(36, raw)
        txt = raw.decode("utf-8")
        self.assertNotIn("sorry", txt.lower())
        self.assertNotIn("omega", txt)
        self.assertIn("set_option autoImplicit false", txt)
        self.assertIn("set_option warningAsError true", txt)
        thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", txt)
        self.assertEqual(len(thms), 20)
        for t in thms:
            self.assertIn(f"#print axioms {t}", txt)

    def test_08_six_ring_gate_and_strict_json_guards(self) -> None:
        self.assertEqual(proofgate_g83_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100), 66_000)
        self.assertEqual(proofgate_g83_v2_6ring_gate_bps(0, 100, 100, 100, 100, 100), -10_000)
        self.assertEqual(proofgate_g83_v2_6ring_gate_bps(True, 100, 100, 100, 100, 100), -30_000)  # type: ignore[arg-type]

        with self.assertRaises(ValueError):
            strict_json_loads_g83('{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            strict_json_loads_g83('{"x": NaN}')
        with self.assertRaises(ValueError):
            strict_json_loads_g83('{"x": "' + chr(36) + '"}')

    def test_09_cli_check_g83_mixgreedy_splice_modes_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            sarif_out = td_path / "g83_selftest.sarif.json"

            buf_st = io.StringIO()
            with redirect_stdout(buf_st):
                rc_st = cli_main([
                    "check-g83-mixgreedy-splice",
                    "--self-test",
                    "--format",
                    "json",
                    "--sarif-out",
                    str(sarif_out),
                ])
            self.assertEqual(rc_st, 0)
            st_obj = json.loads(buf_st.getvalue())
            self.assertEqual(st_obj["verdict"], "ACCEPT")
            self.assertEqual(st_obj["gate_bps"], 66_000)
            self.assertTrue(sarif_out.is_file())
            self.assertNotIn(chr(36), sarif_out.read_text(encoding="utf-8"))

            buf_bench = io.StringIO()
            with redirect_stdout(buf_bench):
                rc_bench = cli_main(["check-g83-mixgreedy-splice", "--benchmark", "--format", "json"])
            self.assertEqual(rc_bench, 0)
            bench_obj = json.loads(buf_bench.getvalue())
            self.assertTrue(bench_obj["all_four_arms_verified"])

            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-g83-mixgreedy-splice", "--adversarial-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            adv_sarif = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_sarif["version"], "2.1.0")
            self.assertGreaterEqual(len(adv_sarif["runs"][0]["results"]), 4)

            buf_sp1 = io.StringIO()
            with redirect_stdout(buf_sp1):
                rc_sp1 = cli_main(["check-g83-mixgreedy-splice", "--all-fail-splice-demo", "--format", "sarif"])
            self.assertEqual(rc_sp1, 1)
            sp_sarif = json.loads(buf_sp1.getvalue())
            self.assertEqual(sp_sarif["runs"][0]["properties"]["verdict"], "RECOVERABLE_SPLICE")

            buf_sp0 = io.StringIO()
            with redirect_stdout(buf_sp0):
                rc_sp0 = cli_main([
                    "check-g83-mixgreedy-splice",
                    "--all-fail-splice-demo",
                    "--allow-recoverable-splice",
                    "--format",
                    "json",
                ])
            self.assertEqual(rc_sp0, 0)
            self.assertEqual(json.loads(buf_sp0.getvalue())["verdict"], "RECOVERABLE_SPLICE")

            bundle_path = td_path / "clean_bundle.json"
            bundle_path.write_text(json.dumps(build_g83_selftest_bundle()), encoding="utf-8")
            buf_junit = io.StringIO()
            with redirect_stdout(buf_junit):
                rc_junit = cli_main(["check-g83-mixgreedy-splice", str(bundle_path), "--format", "junit"])
            self.assertEqual(rc_junit, 0)
            self.assertIn("ProofGate.G83MixGreedyUnbiasedVendiSplice", buf_junit.getvalue())

            py_pool = td_path / "rollout_dir"
            (py_pool / "arm_alpha").mkdir(parents=True)
            (py_pool / "arm_beta").mkdir(parents=True)
            (py_pool / "arm_gamma").mkdir(parents=True)
            (py_pool / "arm_alpha" / "s1.py").write_text(
                "def f(xs):\n  t = 0\n  for x in xs:\n    if x % 2 == 0:\n      t += x * x\n  return t\n",
                encoding="utf-8",
            )
            (py_pool / "arm_beta" / "s2.py").write_text(
                "def f(xs):\n  if not xs:\n    return 0\n  return (xs[0]*xs[0] if xs[0]%2==0 else 0) + f(xs[1:])\n",
                encoding="utf-8",
            )
            (py_pool / "arm_gamma" / "s3.py").write_text(
                "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                encoding="utf-8",
            )
            buf_dir = io.StringIO()
            with redirect_stdout(buf_dir):
                rc_dir = cli_main(["check-g83-mixgreedy-splice", str(py_pool), "--vendi-floor", "2.0", "--format", "json"])
            self.assertEqual(rc_dir, 0)
            self.assertEqual(json.loads(buf_dir.getvalue())["verdict"], "PASS")

            buf_bad = io.StringIO()
            with redirect_stdout(buf_bad):
                rc_bad = cli_main(["check-g83-mixgreedy-splice", str(bundle_path), "--vendi-floor", "-1.0"])
            self.assertEqual(rc_bad, 1)

    def test_10_action_runner_and_cloudrun_http_endpoints(self) -> None:
        self.assertIn("check-g83-mixgreedy-splice", ALLOWED_ACTION_MODES)
        self.assertIn("check-g83-mixgreedy-splice", SARIF_OUT_MODES)

        with patch.dict(
            os.environ,
            {
                "INPUT_MODE": "check-g83-mixgreedy-splice",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "sarif",
            },
            clear=False,
        ):
            buf_act = io.StringIO()
            with redirect_stdout(buf_act):
                self.assertEqual(run_from_env(), 0)
            act_sarif = json.loads(buf_act.getvalue())
            self.assertEqual(act_sarif["version"], "2.1.0")
            self.assertNotIn(chr(36), buf_act.getvalue())

        st_h, hdr_h, body_h = handle_g83_http("GET", "/v1/audit/g83/health", {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(hdr_h["X-Content-Type-Options"], "nosniff")
        self.assertEqual(json.loads(body_h.decode("utf-8"))["version"], MODULE_VERSION_G83)

        st_ok, _, body_ok = handle_g83_http(
            "POST",
            "/v1/audit/g83",
            {"Content-Type": "application/json"},
            json.dumps(build_g83_selftest_bundle()).encode("utf-8"),
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(json.loads(body_ok.decode("utf-8"))["verdict"], "PASS")

        st_sadv, hdr_sadv, body_sadv = handle_g83_http(
            "POST",
            "/v1/audit/g83/sarif",
            {"Content-Type": "application/json"},
            json.dumps(build_g83_adversarial_demo_bundle()).encode("utf-8"),
        )
        self.assertEqual(st_sadv, 422)
        self.assertIn("application/sarif+json", hdr_sadv["Content-Type"])
        self.assertNotIn(chr(36), body_sadv.decode("utf-8"))
        self.assertGreaterEqual(len(json.loads(body_sadv.decode("utf-8"))["runs"][0]["results"]), 4)

        self.assertEqual(handle_g83_http("GET", "/v1/audit/g83/sarif", {}, b"")[0], 405)
        self.assertEqual(handle_g83_http("POST", "/v1/audit/g83", {"Content-Type": "text/plain"}, b"{}")[0], 415)
        self.assertEqual(handle_g83_http("POST", "/v1/audit/g83", {"Content-Type": "application/json"}, b"{" * 300_000)[0], 413)
        self.assertEqual(handle_g83_http("POST", "/v1/audit/g83", {"Content-Type": "application/json"}, b'{"a":1,"a":2}')[0], 400)


if __name__ == "__main__":
    unittest.main()
