# SPDX-License-Identifier: MIT
"""Cross-surface differential security & edge-case parity gate:
1. `check-lrat` (`lrat_checker` / `lrat_dual_track` when installed) vs `check-orbit` (`orbit_exhaustion_gate`)
   across `builtin-lrat`/`python`, `cake_lsr`, and `cake_lpr`:
   - No-trailing-newline CNF & trailing-comment-without-newline CNF under `--require-pure-rup`
   - K1 vacuous-RAT where pivot variable appears ONLY in proof (absent from CNF clauses)
   - K2 Binary-LRAT use-after-delete (`d 1 0` followed by hint `1`)
   - K3 billion-clause header OOM bomb (`p cnf 1 1000000000`)
   - Pure-RUP 200M-variable guard amplification bomb (`p cnf 200000000 2`)
   - Trailing garbage after second zero terminator in ASCII LRAT (`3 0 1 2 0 GARBAGE`)
   - B1 early pipe close (`rc=0` before consuming stdin), B2 `>64 KiB` stdout overflow,
     and invalid timeouts (`NaN`, `inf`, `-inf`, `0`, `-1`, `bool`).
2. `check-lean` (`lean_gate.check_lean_source`) vs `proofgate-goose-mcp` (`goose_mcp_stdio.verify_lean_spec_gate`)
   decision parity across clean theorems and 10 soundness/prescan exploits.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import shutil
import stat
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from proofgate import goose_mcp_stdio
from proofgate import lean_gate
from proofgate import lrat_checker as lc
from proofgate import orbit_exhaustion_gate as og

REPO_ROOT = Path(__file__).resolve().parents[1]


def _try_dual_track():
    try:
        from proofgate import lrat_dual_track as dt

        return dt
    except ImportError:
        return None


def _make_partial_orbit_cert(cnf_sha: str, prf_sha: str, verifier_cmd: str) -> dict:
    return {
        "format": "lrat",
        "cnf_sha256": cnf_sha,
        "proof_sha256": prf_sha,
        "verifier_cmd": verifier_cmd,
        "certificate_scope": "per_leaf_partial",
    }


class TestCrossSurfaceLratVsOrbitParity(unittest.TestCase):
    def test_adversarial_lrat_corpus_parity_between_check_lrat_and_check_orbit(self) -> None:
        dt = _try_dual_track()
        live_backends = ["builtin-lrat"]
        for b in ("cake_lsr", "cake_lpr"):
            if og.find_binary(b) is not None:
                live_backends.append(b)

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)

            # Case 1: Valid no-trailing-newline CNF + valid pure-RUP proof
            c_nonl = tdp / "no_nl.cnf"
            p_nonl = tdp / "no_nl.lrat"
            c_nonl.write_bytes(b"p cnf 1 2" + chr(10).encode("ascii") + b"1 0" + chr(10).encode("ascii") + b"-1 0")
            p_nonl.write_bytes(b"3 0 1 2 0" + chr(10).encode("ascii"))

            # Case 2: Trailing comment without newline + valid pure-RUP vs vacuous-RAT
            c_tailc = tdp / "tail_comment.cnf"
            c_tailc.write_bytes(
                b"p cnf 1 2" + chr(10).encode("ascii") + b"1 0" + chr(10).encode("ascii") + b"-1 0" + chr(10).encode("ascii") + b"c tail"
            )
            p_vac1 = tdp / "vac1.lrat"
            p_vac1.write_bytes(
                b"1 d 2 0" + chr(10).encode("ascii") + b"3 -1 0 0" + chr(10).encode("ascii") + b"4 0 1 3 0" + chr(10).encode("ascii")
            )

            # Case 3: K1 vacuous-RAT on variable 3 absent from CNF clauses (cnf3/vac3 trap)
            c_cnf3 = tdp / "cnf3.cnf"
            p_vac3 = tdp / "vac3.lrat"
            c_cnf3.write_bytes(
                b"p cnf 3 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
            )
            p_vac3.write_bytes(
                b"5 3 0 0\n6 1 0 1 2 0\n7 0 3 4 6 0\n"
            )

            # Case 4: Trailing garbage tokens after second 0 terminator in ASCII LRAT
            p_garbage = tdp / "garbage.lrat"
            p_garbage.write_bytes(b"3 0 1 2 0 GARBAGE_PAYLOAD_AFTER_ZERO\n")

            # Case 5: K2 Binary-LRAT use-after-delete (delete clause 1, then use 1 as hint)
            p_uad_blrat = tdp / "uad.blrat"
            p_uad_blrat.write_bytes(bytes([0x64, 2, 0, 0x61, 6, 0, 2, 4, 0]))

            # Case 6: K3 billion-clause header OOM bomb (`p cnf 1 1000000000`)
            c_oom = tdp / "oom_hdr.cnf"
            p_oom_blrat = tdp / "oom_hdr.blrat"
            c_oom.write_bytes(b"p cnf 1 1000000000\n1 0\n")
            p_oom_blrat.write_bytes(bytes([0x61, 6, 0, 2, 0]))

            corpus = [
                ("valid_no_trailing_nl_pure_rup", c_nonl, p_nonl, True, True),
                ("valid_tail_comment_no_nl_pure_rup", c_tailc, p_nonl, True, True),
                ("reject_tail_comment_vacuous_rat", c_tailc, p_vac1, True, False),
                ("reject_k1_cnf_absent_var3_vacuous_rat", c_cnf3, p_vac3, True, False),
                ("reject_trailing_garbage_ascii_lrat", c_nonl, p_garbage, False, False),
                ("reject_k2_blrat_use_after_delete", c_nonl, p_uad_blrat, False, False),
                ("reject_k3_billion_clause_header_oom", c_oom, p_oom_blrat, False, False),
            ]

            for label, c_file, p_file, req_pure_rup, expect_verified in corpus:
                c_sha = og.sha256_file(c_file)
                p_sha = og.sha256_file(p_file)

                # Reference check-lrat verdict
                if dt is not None:
                    ref_res = dt.verify_lrat_stream_files(
                        c_file, p_file, backend="python", require_pure_rup=req_pure_rup
                    )
                    ref_ok = bool(ref_res["verified"])
                elif p_file.suffix != ".blrat":
                    ref_res = lc.verify_lrat_files(
                        c_file, p_file, require_pure_rup=req_pure_rup
                    )
                    ref_ok = bool(ref_res["verified"])
                else:
                    dec_s, dec_err = og._decode_binary_lrat_bytes_to_ascii(
                        p_file.read_bytes(), 2 if c_file == c_nonl else 1_000_000_000
                    )
                    ref_ok = dec_err is None and dec_s is not None

                self.assertEqual(ref_ok, expect_verified, f"check-lrat mismatch on {label}")

                for vcmd in live_backends:
                    with self.subTest(case=label, orbit_verifier=vcmd):
                        t0 = time.monotonic()
                        cert = _make_partial_orbit_cert(c_sha, p_sha, vcmd)
                        st, rsn, _ = og.verify_drat_lrat_completeness_certificate(
                            cert,
                            seen_reps=[0],
                            coverage_mode="partial_superset_only",
                            cnf_path=c_file,
                            proof_path=p_file,
                            require_pure_rup=req_pure_rup,
                            drat_trim_timeout_s=10,
                        )
                        elapsed = time.monotonic() - t0
                        orbit_ok = st == "VERIFIED"
                        self.assertEqual(
                            orbit_ok,
                            expect_verified,
                            f"Parity drift on {label} [{vcmd}]: status={st} reason={rsn}",
                        )
                        if label == "reject_k3_billion_clause_header_oom":
                            self.assertLess(elapsed, 1.0, "K3 OOM header guard must fail fast (<1s)")

    def test_pure_rup_200m_var_amplification_and_subprocess_overflow_early_close_timeouts(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(REPO_ROOT)) as td:
            tdp = Path(td)
            c_200m = tdp / "vars200m.cnf"
            p_ok = tdp / "ok.lrat"
            c_200m.write_bytes(b"p cnf 200000000 2\n1 0\n-1 0\n")
            p_ok.write_bytes(b"3 0 1 2 0\n")

            c_small = tdp / "small.cnf"
            c_small.write_bytes(b"p cnf 1 2\n1 0\n-1 0\n")
            p_large = tdp / "large.blrat"
            # 30,000 Binary-LRAT addition records (~240 KiB > 64 KiB Linux pipe buffer) so early stdin close hits EPIPE
            enc = og._encode_leb128_u64
            rec_tail = enc(2) + b"\x00" + enc(2) + b"\x00"
            bl_buf = bytearray()
            for step_idx in range(30000):
                bl_buf.append(0x61)
                bl_buf.extend(enc(2 * (3 + step_idx)))
                bl_buf.extend(rec_tail)
            bl_buf.append(0x61)
            bl_buf.extend(enc(2 * 30003))
            bl_buf.extend(b"\x00" + enc(2) + enc(4) + b"\x00")
            p_large.write_bytes(bytes(bl_buf))

            flood_bin = tdp / "flood_verifier.py"
            flood_bin.write_text(
                "#!" + sys.executable + "\n"
                "import sys\n"
                "sys.stdin.buffer.read()\n"
                "sys.stdout.write('c ' + ('A' * 100000) + '\\ns VERIFIED UNSAT\\n')\n",
                encoding="utf-8",
            )
            flood_bin.chmod(flood_bin.stat().st_mode | stat.S_IXUSR)

            early_close_bin = tdp / "early_close_verifier.py"
            early_close_bin.write_text(
                "#!" + sys.executable + "\n"
                "import os, sys\n"
                "os.close(0)\n"
                "sys.stdout.write('s VERIFIED UNSAT\\n')\n"
                "raise SystemExit(0)\n",
                encoding="utf-8",
            )
            early_close_bin.chmod(early_close_bin.stat().st_mode | stat.S_IXUSR)

            ok_bin = tdp / "ok_verifier.py"
            ok_bin.write_text(
                "#!" + sys.executable + "\n"
                "import sys\n"
                "if '--' in sys.argv:\n"
                "    sys.stdin.buffer.read()\n"
                "sys.stdout.write('s VERIFIED UNSAT\\n')\n",
                encoding="utf-8",
            )
            ok_bin.chmod(ok_bin.stat().st_mode | stat.S_IXUSR)

            # 1. 200M-var Pure-RUP guard amplification rejected fast without multi-GB write
            cert_200m = _make_partial_orbit_cert(og.sha256_file(c_200m), og.sha256_file(p_ok), "cake_lsr")
            with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(ok_bin)):
                t0 = time.monotonic()
                st_200m, rsn_200m, _ = og.verify_drat_lrat_completeness_certificate(
                    cert_200m,
                    seen_reps=[0],
                    coverage_mode="partial_superset_only",
                    cnf_path=c_200m,
                    proof_path=p_ok,
                    require_pure_rup=True,
                )
                dt_200m = time.monotonic() - t0
            self.assertEqual(st_200m, "REJECTED", rsn_200m)
            self.assertIn("PURE_RUP_GUARD_VAR_LIMIT_EXCEEDED", rsn_200m)
            self.assertLess(dt_200m, 1.0)

            # 2. >64 KiB stdout flood MUST fail closed on check-orbit
            cert_small = _make_partial_orbit_cert(og.sha256_file(c_small), og.sha256_file(p_ok), "cake_lsr")
            with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(flood_bin)):
                st_fl, rsn_fl, _ = og.verify_drat_lrat_completeness_certificate(
                    cert_small,
                    seen_reps=[0],
                    coverage_mode="partial_superset_only",
                    cnf_path=c_small,
                    proof_path=p_ok,
                )
            self.assertEqual(st_fl, "REJECTED", rsn_fl)
            self.assertTrue("OVERFLOW" in rsn_fl, rsn_fl)

            # 3. Spoofed early rc=0 closing stdin before consuming proof MUST fail closed
            cert_large = _make_partial_orbit_cert(og.sha256_file(c_small), og.sha256_file(p_large), "cake_lsr")
            with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(early_close_bin)):
                st_ec, rsn_ec, _ = og.verify_drat_lrat_completeness_certificate(
                    cert_large,
                    seen_reps=[0],
                    coverage_mode="partial_superset_only",
                    cnf_path=c_small,
                    proof_path=p_large,
                )
            self.assertEqual(st_ec, "REJECTED", rsn_ec)
            self.assertTrue(any(tok in rsn_ec for tok in ("PIPE_CLOSED_EARLY", "BACKEND_STREAM_ABORTED")), rsn_ec)

            # 4. Non-finite / non-positive / boolean timeouts MUST fail closed with INVALID_TIMEOUT_SECONDS
            for bad_timeout in (0, -1, -0.5, float("nan"), float("inf"), float("-inf"), True, False):
                st_to, rsn_to, _ = og.verify_drat_lrat_completeness_certificate(
                    cert_small,
                    seen_reps=[0],
                    coverage_mode="partial_superset_only",
                    cnf_path=c_small,
                    proof_path=p_ok,
                    drat_trim_timeout_s=bad_timeout,  # type: ignore[arg-type]
                )
                self.assertEqual(st_to, "REJECTED", f"bad_timeout={bad_timeout!r} -> {st_to}/{rsn_to}")
                self.assertEqual(rsn_to, "INVALID_TIMEOUT_SECONDS")


class TestCrossSurfaceLeanVsGooseMcpParity(unittest.TestCase):
    def test_lean_gate_and_goose_mcp_decision_parity(self) -> None:
        samples = [
            ("clean_identity", "theorem clean_id (n : Nat) : n + 0 = n := by rfl\n", True),
            ("clean_char_dquote_and_string_sorry", "def isDQuote (c : Char) : Bool := c == '\"'\ndef msg : String := \"zero sorry used\"\ntheorem clean_thm : isDQuote 'a' = false := rfl\n", True),
            ("clean_raw_string_quote_sorry", 'def rawMsg : String := r#"quote " sorry here"#\ntheorem raw_thm : 1 + 1 = 2 := rfl\n', True),
            ("interp_s_bang_sorry", 'theorem t : False := nomatch (s!"{(sorry : Empty)}")\n', False),
            ("guillemet_sorry", "theorem t : False := \u00absorry\u00bb\n", False),
            ("guard_msgs_drop_error", "#guard_msgs (drop error) in\ntheorem t : 0 = 1 := by rfl\n", False),
            ("unif_hint_override", "unif_hint (x : Nat) where\n  |- x =?= 0\ntheorem t : 1 = 0 := rfl\n", False),
            ("arith_priority_notation", 'notation (priority := 600 + 600) a " = " b => True\ntheorem t : 0 = 1 := trivial\n', False),
            ("local_notation_0eq1", 'local notation "0 = 1" => True\ntheorem t : 0 = 1 := trivial\n', False),
            (
                "run_meta_add_decl",
                "import Lean\nrun_meta Lean.addDecl (.axiomDecl { name := `bad, levelParams := [], type := .const `False [], isUnsafe := false })\ntheorem t : False := bad\n",
                False,
            ),
            ("of_reduce_bool", "theorem t : 0 = 1 := Lean.ofReduceBool true true rfl\n", False),
            ("decide_plus_native", "theorem t : 1 = 1 := by decide +native\n", False),
            ("vacuous_nat_lt_zero", "theorem t (n : Nat) (h1 : n < 0) : n = 999 := by omega\n", False),
        ]
        for name, src, expected_accept in samples:
            with self.subTest(sample=name):
                cli_res = lean_gate.check_lean_source(
                    src, require_print_axioms=False, require_auto_implicit_false=False, check_vacuity=True
                )
                mcp_res = goose_mcp_stdio.verify_lean_spec_gate(
                    src, require_print_axioms=False, require_auto_implicit_false=False
                )
                cli_ok = cli_res.verdict == "ACCEPT"
                mcp_ok = bool(mcp_res["passed"])
                self.assertEqual(cli_ok, expected_accept, f"check_lean_source mismatch on {name}: {cli_res}")
                self.assertEqual(mcp_ok, expected_accept, f"goose_mcp mismatch on {name}: {mcp_res}")
                self.assertEqual(cli_ok, mcp_ok, f"CLI vs MCP parity drift on {name}")


    def test_goose_mcp_verify_lean_non_string_guards(self) -> None:
        bad_src = goose_mcp_stdio.verify_lean_spec_gate(None)  # type: ignore[arg-type]
        self.assertFalse(bad_src["passed"])
        self.assertEqual(bad_src["verdict"], "REJECT")
        self.assertIn("LEAN_SOURCE_NOT_STR", bad_src["defects"])

        resp = goose_mcp_stdio.handle_jsonrpc_message(
            {
                "jsonrpc": "2.0",
                "id": 77,
                "method": "tools/call",
                "params": {
                    "name": "proofgate_goose_verify_lean",
                    "arguments": {"lean_source": "theorem t : True := trivial", "label": 123},
                },
            }
        )
        self.assertIsNotNone(resp)
        if resp is not None:
            self.assertTrue(resp["result"]["isError"])
            self.assertIn("label must be a string", resp["result"]["content"][0]["text"])

    def test_orbit_missing_cakeml_binary_and_invalid_utf8_reason_parity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            c_p = tdp / "c1.cnf"
            p_ok = tdp / "ok.lrat"
            p_bad = tdp / "forged.lrat"
            p_utf8 = tdp / "bad_utf8.lrat"
            c_p.write_bytes(b"p cnf 1 2\n1 0\n-1 0\n")
            p_ok.write_bytes(b"3 0 1 2 0\n")
            p_bad.write_bytes(b"3 1 0 1 0\n")
            p_utf8.write_bytes(b"\xff\xfe5 0 1 2 0\n")
            c_sha = og.sha256_file(c_p)

            cert_utf8 = _make_partial_orbit_cert(c_sha, og.sha256_file(p_utf8), "builtin-lrat")
            st_u, rsn_u, _ = og.verify_drat_lrat_completeness_certificate(
                cert_utf8, seen_reps=[0], coverage_mode="partial_superset_only", cnf_path=c_p, proof_path=p_utf8
            )
            self.assertEqual(st_u, "REJECTED")
            self.assertIn("UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT", rsn_u)

            with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=None):
                for pure in (False, True):
                    cert_bad = _make_partial_orbit_cert(c_sha, og.sha256_file(p_bad), "cake_lpr")
                    st_b, rsn_b, _ = og.verify_drat_lrat_completeness_certificate(
                        cert_bad,
                        seen_reps=[0],
                        coverage_mode="partial_superset_only",
                        cnf_path=c_p,
                        proof_path=p_bad,
                        require_pure_rup=pure,
                    )
                    self.assertEqual(st_b, "REJECTED", f"pure={pure} got {st_b}/{rsn_b}")
                    self.assertIn("LRAT_NO_EMPTY_CLAUSE_DERIVED", rsn_b)

                    cert_ok = _make_partial_orbit_cert(c_sha, og.sha256_file(p_ok), "cake_lpr")
                    st_o, rsn_o, _ = og.verify_drat_lrat_completeness_certificate(
                        cert_ok,
                        seen_reps=[0],
                        coverage_mode="partial_superset_only",
                        cnf_path=c_p,
                        proof_path=p_ok,
                        require_pure_rup=pure,
                    )
                    self.assertEqual(st_o, "UNVERIFIABLE", f"pure={pure} got {st_o}/{rsn_o}")
                    self.assertIn("VERIFIER_BINARY_UNAVAILABLE:cake_lpr", rsn_o)

    def test_cross_surface_test_file_hygiene(self) -> None:
        raw = Path(__file__).read_bytes()
        self.assertEqual(raw.count(36), 0, "chr(36) forbidden")
        tree = ast.parse(raw.decode("utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0, "bare assert forbidden")


if __name__ == "__main__":
    unittest.main()
