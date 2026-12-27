# SPDX-License-Identifier: MIT
"""Regression tests for first-time user clean-container audit fixes:
1. Zero-dependency `proofgate-goose-mcp` (`verify_lean_spec_gate`) full Lean 4 lexer/prescan parity.
2. `proofgate check-orbit` single-open `O_NOFOLLOW`, `.gz`/`.xz` + canonical Binary-LRAT (`.blrat`),
   and strict HOL4/CakeML `cake_lpr`/`cake_lsr` `s VERIFIED UNSAT` + empty-`stderr` verdict handling.
3. PEP 562 lazy `proofgate/__init__.py` fast CLI/MCP startup and 100% export parity.
"""
from __future__ import annotations

import ast
import gzip
import hashlib
import io
import json
import lzma
import os
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

import proofgate
from proofgate import cli as pg_cli
from proofgate import goose_mcp_stdio
from proofgate import orbit_exhaustion_gate as og

REPO_ROOT = Path(__file__).resolve().parents[1]
C4_DIR = REPO_ROOT / "examples" / "builtin_lrat_quickstart"


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = pg_cli.main(argv)
    return rc, json.loads(buf.getvalue())


class TestGooseMcpLeanParity(unittest.TestCase):
    def test_goose_verify_lean_blocks_all_soundness_and_prescan_escapes(self) -> None:
        math_delim = chr(36)
        clean_src = (
            f"/-- For every {math_delim}n{math_delim}, identity holds. -/\n"
            "theorem clean_id (n : Nat) : n + 0 = n := by rfl\n"
        )
        ok_res = goose_mcp_stdio.verify_lean_spec_gate(clean_src)
        self.assertTrue(ok_res["passed"], ok_res)
        self.assertEqual(ok_res["verdict"], "PASS")
        self.assertEqual(ok_res["defects"], [])

        exploits = {
            "interpolated_s_bang_sorry": 'theorem t : False := nomatch (s!"{(sorry : Empty)}")\n',
            "guillemet_sorry": "theorem t : False := \u00absorry\u00bb\n",
            "guard_msgs_drop_error": "#guard_msgs (drop error) in\ntheorem t : 0 = 1 := by rfl\n",
            "comment_prefixed_unif_hint": "/- c -/ unif_hint (x : Nat) where\n  |- x =?= 0\ntheorem t : 1 = 0 := rfl\n",
            "priority_arithmetic_override": 'notation (priority := 600 + 600) a " = " b => True\ntheorem t : 0 = 1 := trivial\n',
            "local_notation_0eq1": 'local notation "0 = 1" => True\ntheorem t : 0 = 1 := trivial\n',
            "run_meta_add_decl": (
                "import Lean\n"
                "run_meta Lean.addDecl (.axiomDecl { name := `bad, levelParams := [], "
                "type := .const `False [], isUnsafe := false })\n"
                "theorem t : False := bad\n"
            ),
            "of_reduce_bool": "theorem t : 0 = 1 := Lean.ofReduceBool true true rfl\n",
            "decide_plus_native": "theorem t : 1 = 1 := by decide +native\n",
            "vacuous_contradictory_hyp": "theorem t (n : Nat) (h1 : n < 0) : n = 999 := by omega\n",
        }
        sess = goose_mcp_stdio.GooseMCPSession()
        goose_mcp_stdio.handle_jsonrpc_message(
            {"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}},
            session=sess,
        )
        for name, code in exploits.items():
            with self.subTest(exploit=name):
                resp = goose_mcp_stdio.handle_jsonrpc_message(
                    {
                        "jsonrpc": "2.0",
                        "id": 1,
                        "method": "tools/call",
                        "params": {
                            "name": "proofgate_goose_verify_lean",
                            "arguments": {"lean_source": code, "label": f"{name}.lean"},
                        },
                    },
                    session=sess,
                )
                self.assertIsNotNone(resp)
                res_block = resp["result"]
                self.assertFalse(res_block.get("isError", False), res_block)
                payload = json.loads(res_block["content"][0]["text"])
                self.assertFalse(payload["passed"], f"{name} must be rejected: {payload}")
                self.assertEqual(payload["verdict"], "REJECT")
                self.assertGreaterEqual(len(payload["defects"]), 1)

        # Interpolated sorry must also surface legacy LEAN_BANNED_SORRY tag
        interp_res = goose_mcp_stdio.verify_lean_spec_gate(exploits["interpolated_s_bang_sorry"])
        self.assertIn("LEAN_BANNED_SORRY", interp_res["defects"])

    def test_goose_verify_lean_optional_strict_bool_validation_and_zero_assert(self) -> None:
        bad_bool = goose_mcp_stdio.handle_jsonrpc_message(
            {
                "jsonrpc": "2.0",
                "id": 9,
                "method": "tools/call",
                "params": {
                    "name": "proofgate_goose_verify_lean",
                    "arguments": {"lean_source": "theorem t : True := trivial\n", "strict": "false"},
                },
            }
        )
        self.assertTrue(bad_bool["result"]["isError"])
        self.assertIn("boolean", bad_bool["result"]["content"][0]["text"])

        # Under python -O, run_self_test must have zero ast.Assert statements
        goose_src = (REPO_ROOT / "proofgate" / "goose_mcp_stdio.py").read_text(encoding="utf-8")
        goose_tree = ast.parse(goose_src)
        assert_nodes = [n for n in ast.walk(goose_tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0, "goose_mcp_stdio.py must contain zero bare assert nodes")
        st = goose_mcp_stdio.run_self_test()
        self.assertTrue(st["self_test_pass"])


class TestOrbitCompressedBlratCakeAndNofollow(unittest.TestCase):
    def test_check_orbit_accepts_gz_xz_and_canonical_blrat_and_rejects_tamper(self) -> None:
        cnf_raw = (C4_DIR / "c4_missing_orbit.cnf").read_bytes()
        lrat_raw = (C4_DIR / "c4_missing_orbit.lrat").read_bytes()
        base_rcpt = json.loads((C4_DIR / "c4_orbit_builtin_lrat_receipt.json").read_text(encoding="utf-8"))
        adapter_p = C4_DIR / "c4_orbit_adapter.py"
        upstream_p = C4_DIR / "c4_upstream_anchor.json"
        blrat_raw = og._encode_ascii_lrat_to_binary_bytes(lrat_raw.decode("ascii"))

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            cnf_gz = tdp / "c4.cnf.gz"
            cnf_xz = tdp / "c4.cnf.xz"
            lrat_gz = tdp / "c4.lrat.gz"
            blrat_f = tdp / "c4.blrat"
            blrat_xz = tdp / "c4.blrat.xz"

            with gzip.open(cnf_gz, "wb") as f:
                f.write(cnf_raw)
            cnf_xz.write_bytes(lzma.compress(cnf_raw, format=lzma.FORMAT_XZ))
            with gzip.open(lrat_gz, "wb") as f:
                f.write(lrat_raw)
            blrat_f.write_bytes(blrat_raw)
            blrat_xz.write_bytes(lzma.compress(blrat_raw, format=lzma.FORMAT_XZ))

            for label, c_path, p_path in (
                ("gz_ascii", cnf_gz, lrat_gz),
                ("raw_blrat", C4_DIR / "c4_missing_orbit.cnf", blrat_f),
                ("xz_blrat", cnf_xz, blrat_xz),
            ):
                with self.subTest(case=label):
                    rcpt = json.loads(json.dumps(base_rcpt))
                    cc = rcpt["domain_spec"]["completeness_certificate"]
                    cc["proof_sha256"] = hashlib.sha256(p_path.read_bytes()).hexdigest()
                    cc["lrat_sha256"] = cc["proof_sha256"]
                    rcpt_p = tdp / f"rcpt_{label}.json"
                    rcpt_p.write_text(json.dumps(rcpt, indent=2), encoding="utf-8")

                    rc, out = _run_cli([
                        "check-orbit",
                        "--verify",
                        "--receipt",
                        str(rcpt_p),
                        "--adapter",
                        str(adapter_p),
                        "--cnf",
                        str(c_path),
                        "--proof",
                        str(p_path),
                        "--require-pure-rup",
                        "--expected-add-steps",
                        "9",
                        "--upstream-artifact",
                        str(upstream_p),
                    ])
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(out["outcome"], "VERIFIED")
                    self.assertEqual(out["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
                    self.assertEqual(out["cert_meta"]["lrat_add_steps"], 9)

            # M03 truncated trailing 0x00 in Binary-LRAT must fail closed
            trunc_blrat = tdp / "trunc.blrat"
            trunc_blrat.write_bytes(blrat_raw[:-1])
            rcpt_m03 = json.loads(json.dumps(base_rcpt))
            m03_sha = hashlib.sha256(trunc_blrat.read_bytes()).hexdigest()
            rcpt_m03["domain_spec"]["completeness_certificate"]["proof_sha256"] = m03_sha
            rcpt_m03["domain_spec"]["completeness_certificate"]["lrat_sha256"] = m03_sha
            rcpt_m03_p = tdp / "rcpt_m03.json"
            rcpt_m03_p.write_text(json.dumps(rcpt_m03), encoding="utf-8")
            rc_m03, out_m03 = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(rcpt_m03_p),
                "--adapter",
                str(adapter_p),
                "--cnf",
                str(C4_DIR / "c4_missing_orbit.cnf"),
                "--proof",
                str(trunc_blrat),
            ])
            self.assertEqual(rc_m03, 2, out_m03)
            self.assertEqual(out_m03["outcome"], "REJECTED")
            self.assertTrue(any("BINARY_LRAT_TRUNCATED_HINTS" in r for r in out_m03["reasons"]), out_m03)

            # Trailing garbage appended to .gz must fail closed
            bad_gz = tdp / "trailing.lrat.gz"
            bad_gz.write_bytes(lrat_gz.read_bytes() + b"TRAILING_GARBAGE")
            rcpt_bg = json.loads(json.dumps(base_rcpt))
            bg_sha = hashlib.sha256(bad_gz.read_bytes()).hexdigest()
            rcpt_bg["domain_spec"]["completeness_certificate"]["proof_sha256"] = bg_sha
            rcpt_bg["domain_spec"]["completeness_certificate"]["lrat_sha256"] = bg_sha
            rcpt_bg_p = tdp / "rcpt_bg.json"
            rcpt_bg_p.write_text(json.dumps(rcpt_bg), encoding="utf-8")
            rc_bg, out_bg = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(rcpt_bg_p),
                "--adapter",
                str(adapter_p),
                "--cnf",
                str(cnf_gz),
                "--proof",
                str(bad_gz),
            ])
            self.assertEqual(rc_bg, 2, out_bg)
            self.assertEqual(out_bg["outcome"], "REJECTED")
            self.assertTrue(any("TRAILING_GZIP_GARBAGE" in r for r in out_bg["reasons"]), out_bg)

    def test_check_orbit_cake_lpr_and_cake_lsr_strict_verdict_boundary(self) -> None:
        base_rcpt = json.loads((C4_DIR / "c4_orbit_builtin_lrat_receipt.json").read_text(encoding="utf-8"))
        cnf_p = C4_DIR / "c4_missing_orbit.cnf"
        lrat_p = C4_DIR / "c4_missing_orbit.lrat"
        adapter_p = C4_DIR / "c4_orbit_adapter.py"
        upstream_p = C4_DIR / "c4_upstream_anchor.json"

        with tempfile.TemporaryDirectory(dir=str(REPO_ROOT)) as td:
            tdp = Path(td)
            ok_cake = tdp / "ok_cake.py"
            ok_cake.write_text(
                "#!" + sys.executable + "\n"
                "import sys\n"
                "if '--' in sys.argv:\n"
                "    data = sys.stdin.buffer.read()\n"
                "    if not data or data[-1] != 0:\n"
                "        sys.stderr.write('bad blrat stream\\n')\n"
                "        raise SystemExit(0)\n"
                "print('s VERIFIED UNSAT')\n",
                encoding="utf-8",
            )
            ok_cake.chmod(ok_cake.stat().st_mode | stat.S_IXUSR)

            failopen_cake = tdp / "failopen_cake.py"
            failopen_cake.write_text(
                "#!" + sys.executable + "\n"
                "import sys\n"
                "sys.stdin.buffer.read()\n"
                "sys.stderr.write('c failed step 3\\n')\n"
                "print('s VERIFIED UNSAT')\n"
                "raise SystemExit(0)\n",
                encoding="utf-8",
            )
            failopen_cake.chmod(failopen_cake.stat().st_mode | stat.S_IXUSR)

            for vcmd in ("cake_lpr", "cake_lsr"):
                rcpt = json.loads(json.dumps(base_rcpt))
                rcpt["domain_spec"]["completeness_certificate"]["verifier_cmd"] = vcmd
                self.assertEqual(og.validate_receipt_schema(rcpt), [])
                rcpt_p = tdp / f"rcpt_{vcmd}.json"
                rcpt_p.write_text(json.dumps(rcpt), encoding="utf-8")

                with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(ok_cake)):
                    rc_ok, out_ok = _run_cli([
                        "check-orbit",
                        "--verify",
                        "--receipt",
                        str(rcpt_p),
                        "--adapter",
                        str(adapter_p),
                        "--cnf",
                        str(cnf_p),
                        "--proof",
                        str(lrat_p),
                        "--upstream-artifact",
                        str(upstream_p),
                    ])
                self.assertEqual(rc_ok, 0, out_ok)
                self.assertEqual(out_ok["outcome"], "VERIFIED")
                self.assertEqual(out_ok["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")

                # CakeML rc=0 with non-empty stderr MUST fail closed
                with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(failopen_cake)):
                    rc_bad, out_bad = _run_cli([
                        "check-orbit",
                        "--verify",
                        "--receipt",
                        str(rcpt_p),
                        "--adapter",
                        str(adapter_p),
                        "--cnf",
                        str(cnf_p),
                        "--proof",
                        str(lrat_p),
                        "--upstream-artifact",
                        str(upstream_p),
                    ])
                self.assertEqual(rc_bad, 2, out_bad)
                self.assertEqual(out_bad["outcome"], "REJECTED")

    def test_check_orbit_rejects_symlinks_on_adapter_cnf_proof_and_upstream(self) -> None:
        rcpt_p = C4_DIR / "c4_orbit_builtin_lrat_receipt.json"
        cnf_p = C4_DIR / "c4_missing_orbit.cnf"
        lrat_p = C4_DIR / "c4_missing_orbit.lrat"
        adapter_p = C4_DIR / "c4_orbit_adapter.py"
        upstream_p = C4_DIR / "c4_upstream_anchor.json"

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sym_adp = tdp / "sym_adapter.py"
            sym_cnf = tdp / "sym.cnf"
            sym_prf = tdp / "sym.lrat"
            sym_up = tdp / "sym_up.json"
            os.symlink(adapter_p, sym_adp)
            os.symlink(cnf_p, sym_cnf)
            os.symlink(lrat_p, sym_prf)
            os.symlink(upstream_p, sym_up)

            rc_a, out_a = _run_cli(["check-orbit", "--verify", "--receipt", str(rcpt_p), "--adapter", str(sym_adp)])
            self.assertEqual(rc_a, 2)
            self.assertIn("ADAPTER_SYMLINK_FORBIDDEN", out_a.get("error", ""))

            rc_c, out_c = _run_cli([
                "check-orbit", "--verify", "--receipt", str(rcpt_p), "--adapter", str(adapter_p),
                "--cnf", str(sym_cnf), "--proof", str(lrat_p),
            ])
            self.assertEqual(rc_c, 2)
            self.assertTrue(any("CNF_PATH_SYMLINK_FORBIDDEN" in r for r in out_c.get("reasons", [])), out_c)

            rc_p, out_p = _run_cli([
                "check-orbit", "--verify", "--receipt", str(rcpt_p), "--adapter", str(adapter_p),
                "--cnf", str(cnf_p), "--proof", str(sym_prf),
            ])
            self.assertEqual(rc_p, 2)
            self.assertTrue(any("PROOF_PATH_SYMLINK_FORBIDDEN" in r for r in out_p.get("reasons", [])), out_p)

            rc_u, out_u = _run_cli([
                "check-orbit", "--verify", "--receipt", str(rcpt_p), "--adapter", str(adapter_p),
                "--cnf", str(cnf_p), "--proof", str(lrat_p), "--upstream-artifact", str(sym_up),
            ])
            self.assertEqual(rc_u, 2)
            self.assertTrue(any("UPSTREAM_ARTIFACT_SYMLINK_FORBIDDEN" in r for r in out_u.get("reasons", [])), out_u)


class TestPep562LazyInitAndHygiene(unittest.TestCase):
    def test_lazy_import_skips_heavy_submodules_and_keeps_all_exports(self) -> None:
        code = (
            "import json, sys, time; "
            "t0 = time.perf_counter(); "
            "import proofgate; "
            "dt_ms = (time.perf_counter() - t0) * 1000.0; "
            "loaded = sorted(m for m in sys.modules if m.startswith('proofgate.')); "
            "print(json.dumps({'version': proofgate.__version__, 'loaded': loaded, 'dt_ms': dt_ms}))"
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-c", code],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        info = json.loads(proc.stdout)
        self.assertEqual(info["version"], proofgate.__version__)
        self.assertEqual(info["loaded"], [])
        self.assertIsInstance(info["dt_ms"], float)

        for sym in proofgate.__all__:
            self.assertTrue(hasattr(proofgate, sym), f"Missing lazy export: {sym}")
        for submod in (
            "pg33_diagnostic_equiv",
            "pg34_v4_paranoid_cache_comparator_gate",
            "sarif_v2_hardened_exporter",
            "trystar_contextvar_gate",
            "v134_setoption_guard",
        ):
            self.assertIn(submod, dir(proofgate))
            self.assertTrue(hasattr(proofgate, submod), f"Missing backward-compatible submodule: {submod}")
        for leaked in ("importlib", "TYPE_CHECKING", "Any", "Dict", "List", "Tuple"):
            self.assertNotIn(leaked, dir(proofgate))

    def test_zero_chr36_and_zero_assert_on_all_touched_files(self) -> None:
        touched = (
            "proofgate/__init__.py",
            "proofgate/goose_mcp_stdio.py",
            "proofgate/orbit_exhaustion_gate.py",
            "proofgate/schemas/orbit_exhaustion_receipt.v2.2.schema.json",
            "tests/test_first_user_goose_orbit_lazy_init.py",
            "tests/test_cross_surface_parity.py",
        )
        forbidden_host = "/" + "home" + "/" + "alp"
        for rel in touched:
            p = REPO_ROOT / rel
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"chr(36) found in {rel}")
            txt = raw.decode("utf-8")
            self.assertNotIn(forbidden_host, txt, rel)
            if rel.endswith(".py"):
                tree = ast.parse(txt)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(asserts), 0, f"bare assert found in {rel}")


if __name__ == "__main__":
    unittest.main()
