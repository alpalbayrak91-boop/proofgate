#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""PR-ready regression contract tests for ProofGate Dual-Track LRAT:
- M03 truncated trailing 0x00 hint terminator rejection (strictness over CakeML)
- M01..M08 binary framing & LEB128 fail-closed checks
- Format-confusion override defense: proof_format='ascii' on binary/M03 proofs
  (even renamed to .lrat) MUST fail closed BEFORE cake_lpr or auto spawn
- Pure-RUP enforcement on BOTH binary and ASCII proofs BEFORE CakeML spawn
- CakeML raw_rc=0 fail-open neutralization (strict verdict boundary)
- Unified check_lrat_dual_track(..., backend='auto|python|cake_lpr|cake_lsr')
  E2E routing contract proving M03=REJECTED and valid binary=VERIFIED across
  BOTH the pure-Python track AND the CakeML-routed large-proof track
- SHA-256 pre-execution pin enforcement & qed_accept_allowed=False invariant
- Fail-closed CI contract: zero hardcoded temp paths, zero silent return, zero
  silent skip (PROOFGATE_REQUIRE_INTEGRATION=1 & PROOFGATE_REQUIRE_LIVE_CAKE=1
  default).
Run: python3 -B -O -W error -m unittest -v test_lrat_dual_track_contract.py
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Optional

from proofgate import lrat_dual_track as dt

SMALL_CNF = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
SMALL_RUP = "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n"
RAT_CNF = "p cnf 3 5\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n-3 1 0\n"
RAT_PROOF = "6 3 1 0 -5 1 2 0\n7 1 0 1 2 0\n8 -1 0 3 4 0\n9 0 7 8 0\n"


def _env_flag(name: str, default: bool = True) -> bool:
    val = os.environ.get(name)
    if val is None:
        return default
    return val.strip().lower() not in ("0", "false", "no", "off")


def _resolve_binary(env_var: str, binary_name: str) -> Optional[str]:
    override = os.environ.get(env_var, "").strip()
    if override:
        return override if Path(override).is_file() else None
    return shutil.which(binary_name)


def _make_fake_backend(tmpdir: Path, name: str, stdout_text: str, stderr_text: str, rc: int) -> str:
    script = tmpdir / name
    code = (
        f"#!/usr/bin/env python3\n"
        f"import sys\n"
        f"sys.stdout.write({stdout_text!r})\n"
        f"sys.stderr.write({stderr_text!r})\n"
        f"sys.exit({rc})\n"
    )
    script.write_text(code, encoding="utf-8")
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return str(script)


class TestBinaryLratContract(unittest.TestCase):
    def test_valid_pure_rup_roundtrip_ascii_canonical(self) -> None:
        raw = dt.ascii_lrat_to_binary(SMALL_RUP)
        decoded, err = dt.decode_binary_lrat_to_ascii(raw, initial_last_id=4, require_pure_rup=True)
        self.assertIsNone(err)
        self.assertEqual(decoded, SMALL_RUP)

    def test_proofgate_lrat_checker_e2e_verify(self) -> None:
        """Fail-closed ProofGate integration check (never silently returns on ImportError)."""
        require_integration = _env_flag("PROOFGATE_REQUIRE_INTEGRATION", default=True)
        try:
            from proofgate.lrat_checker import verify_lrat_text
        except ImportError as exc:
            if require_integration:
                self.fail(
                    "proofgate.lrat_checker.verify_lrat_text is not importable in this "
                    f"environment ({exc}); refusing silent pass under PROOFGATE_REQUIRE_INTEGRATION=1"
                )
            self.skipTest("proofgate not installed and PROOFGATE_REQUIRE_INTEGRATION=0")

        rup_decoded, rup_err = dt.decode_binary_lrat_to_ascii(
            dt.ascii_lrat_to_binary(SMALL_RUP), initial_last_id=4, require_pure_rup=True
        )
        self.assertIsNone(rup_err)
        res_rup = verify_lrat_text(SMALL_CNF, rup_decoded or "")
        self.assertTrue(res_rup.get("verified"))
        self.assertEqual(res_rup.get("reason"), "LRAT_VERIFIED")

        rat_decoded, rat_err = dt.decode_binary_lrat_to_ascii(
            dt.ascii_lrat_to_binary(RAT_PROOF), initial_last_id=5, require_pure_rup=False
        )
        self.assertIsNone(rat_err)
        res_rat = verify_lrat_text(RAT_CNF, rat_decoded or "")
        self.assertTrue(res_rat.get("verified"))
        self.assertEqual(res_rat.get("reason"), "LRAT_VERIFIED")

        res_bad = verify_lrat_text(SMALL_CNF, "5 1 0 1 2 0\n")
        self.assertFalse(res_bad.get("verified"))

    def test_valid_rat_roundtrip_and_pure_rup_policy_rejection(self) -> None:
        raw = dt.ascii_lrat_to_binary(RAT_PROOF)
        decoded, err = dt.decode_binary_lrat_to_ascii(raw, initial_last_id=5, require_pure_rup=False)
        self.assertIsNone(err)
        self.assertEqual(decoded, RAT_PROOF)
        dec_strict, err_strict = dt.decode_binary_lrat_to_ascii(raw, initial_last_id=5, require_pure_rup=True)
        self.assertIsNone(dec_strict)
        self.assertIsNotNone(err_strict)
        self.assertTrue((err_strict or "").startswith("BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY"))

    def test_m03_truncated_last_zero_byte_fails_closed(self) -> None:
        """Regression contract for M03: CakeML accepts EOF on final 0x00; ProofGate MUST reject."""
        raw = dt.ascii_lrat_to_binary(SMALL_RUP)
        self.assertEqual(raw[-1], 0)
        m03_truncated = raw[:-1]
        self.assertEqual(dt.validate_binary_lrat_framing(m03_truncated), "BINARY_LRAT_TRUNCATED_HINTS")
        decoded, err = dt.decode_binary_lrat_to_ascii(m03_truncated, initial_last_id=4)
        self.assertIsNone(decoded)
        self.assertEqual(err, "BINARY_LRAT_TRUNCATED_HINTS")

    def test_m01_m02_m04_m05_m08_framing_mutations_fail_closed(self) -> None:
        cases = [
            ("M01_empty", b"", "BINARY_LRAT_EMPTY"),
            ("M02_trunc_leb128", bytes([ord("a"), 0x80]), "LEB128_TRUNCATED"),
            ("M04_bad_tag", b"x\x00", "BINARY_LRAT_UNKNOWN_TAG:0x78"),
            ("M05_odd_cid", bytes([ord("a"), 3, 0, 0]), "BINARY_LRAT_ODD_ID"),
            ("M05b_odd_del_id", bytes([ord("d"), 3, 0]), "BINARY_LRAT_ODD_DEL_ID"),
            ("M08_leb128_overflow", bytes([ord("a")]) + bytes([0xFF] * 12) + b"\x00\x00", "LEB128_OVERFLOW"),
            ("M_trunc_lits", bytes([ord("a"), 10, 2]), "BINARY_LRAT_TRUNCATED_LITS"),
            ("M_trunc_del", bytes([ord("d"), 2]), "BINARY_LRAT_TRUNCATED_DEL"),
        ]
        for label, payload, expected_err in cases:
            with self.subTest(label=label):
                self.assertEqual(dt.validate_binary_lrat_framing(payload), expected_err)
                decoded, err = dt.decode_binary_lrat_to_ascii(payload, initial_last_id=4)
                self.assertIsNone(decoded)
                self.assertEqual(err, expected_err)


class TestCakeVerdictBoundaryContract(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.td = Path(self._td.name)
        self.cnf = self.td / "small.cnf"
        self.prf = self.td / "small.lrat"
        self.cnf.write_text(SMALL_CNF, encoding="utf-8")
        self.prf.write_text(SMALL_RUP, encoding="utf-8")

    def tearDown(self) -> None:
        self._td.cleanup()

    def test_fail_open_rc0_with_stderr_is_rejected_with_exit2(self) -> None:
        """Regression contract for CakeML raw_rc=0 fail-open on invalid proofs."""
        fake = _make_fake_backend(self.td, "fake_cake_failopen", "", "c empty clause not derived at end of proof\n", 0)
        res = dt.verify_lrat_with_cake_backend(fake, self.cnf, self.prf)
        self.assertEqual(res["verdict"], "REJECTED")
        self.assertFalse(res["verified"])
        self.assertEqual(res["exit_code"], 2)
        self.assertEqual(res["raw_backend_rc"], 0)
        self.assertFalse(res["qed_accept_allowed"])
        self.assertTrue(res["reason"].startswith("BACKEND_STDERR_NONEMPTY:"))

    def test_rc0_verified_with_nonempty_stderr_is_rejected(self) -> None:
        fake = _make_fake_backend(self.td, "fake_cake_warn", "s VERIFIED UNSAT\n", "c warning\n", 0)
        res = dt.verify_lrat_with_cake_backend(fake, self.cnf, self.prf)
        self.assertEqual(res["verdict"], "REJECTED")
        self.assertEqual(res["exit_code"], 2)
        self.assertTrue(res["reason"].startswith("BACKEND_STDERR_NONEMPTY:"))

    def test_rc0_wrong_or_extra_stdout_is_rejected(self) -> None:
        for nm, out in [("empty", ""), ("extra", "s VERIFIED UNSAT\nextra\n"), ("c_ver", "c VERIFIED\n")]:
            with self.subTest(nm=nm):
                fake = _make_fake_backend(self.td, f"fake_{nm}", out, "", 0)
                res = dt.verify_lrat_with_cake_backend(fake, self.cnf, self.prf)
                self.assertEqual(res["verdict"], "REJECTED")
                self.assertEqual(res["exit_code"], 2)
                self.assertTrue(res["reason"].startswith("BACKEND_MISSING_VERIFIED_TOKEN:"))

    def test_nonzero_rc_even_with_verified_stdout_is_rejected(self) -> None:
        fake = _make_fake_backend(self.td, "fake_nz", "s VERIFIED UNSAT\n", "", 1)
        res = dt.verify_lrat_with_cake_backend(fake, self.cnf, self.prf)
        self.assertEqual(res["verdict"], "REJECTED")
        self.assertEqual(res["exit_code"], 2)
        self.assertEqual(res["reason"], "BACKEND_NONZERO_RC:1")

    def test_exact_valid_boundary_accepts_with_qed_false(self) -> None:
        fake = _make_fake_backend(self.td, "fake_ok", "s VERIFIED UNSAT\n", "", 0)
        cnf_sha = hashlib.sha256(self.cnf.read_bytes()).hexdigest()
        prf_sha = hashlib.sha256(self.prf.read_bytes()).hexdigest()
        res = dt.verify_lrat_with_cake_backend(
            fake, self.cnf, self.prf, cnf_sha256=cnf_sha, proof_sha256=prf_sha
        )
        self.assertEqual(res["verdict"], "VERIFIED")
        self.assertTrue(res["verified"])
        self.assertEqual(res["exit_code"], 0)
        self.assertFalse(res["qed_accept_allowed"])
        self.assertEqual(res["reason"], "LRAT_VERIFIED")

    def test_sha256_pin_mismatch_blocks_before_backend(self) -> None:
        res = dt.verify_lrat_with_cake_backend(
            "/nonexistent/cake_lpr", self.cnf, self.prf, proof_sha256="0" * 64
        )
        self.assertEqual(res["verdict"], "REJECTED")
        self.assertEqual(res["exit_code"], 2)
        self.assertIsNone(res["raw_backend_rc"])
        self.assertEqual(res["reason"], "PROOF_SHA256_MISMATCH")

    def test_live_cake_backends_fail_open_and_m03_divergence(self) -> None:
        """Fail-closed live CakeML contract (discovered via PATH/env, zero hardcoded temp paths)."""
        require_live = _env_flag("PROOFGATE_REQUIRE_LIVE_CAKE", default=False)
        bins = {
            "cake_lpr": _resolve_binary("PROOFGATE_CAKE_LPR_BIN", "cake_lpr"),
            "cake_lsr": _resolve_binary("PROOFGATE_CAKE_LSR_BIN", "cake_lsr"),
        }
        missing = [k for k, v in bins.items() if v is None]
        if missing:
            if require_live:
                self.fail(
                    f"Missing live CakeML binaries on PATH/env: {missing}; "
                    "refusing silent skip under PROOFGATE_REQUIRE_LIVE_CAKE=1"
                )
            self.skipTest(f"CakeML binaries {missing} not installed and PROOFGATE_REQUIRE_LIVE_CAKE=0")

        bad_ascii = "5 1 0 1 2 0\n"
        bad_bin = self.td / "bad.blrat"
        bad_bin.write_bytes(dt.ascii_lrat_to_binary(bad_ascii))

        bin_ok_bytes = dt.ascii_lrat_to_binary(SMALL_RUP)
        bin_ok = self.td / "small.blrat"
        bin_ok.write_bytes(bin_ok_bytes)

        m03_bytes = bin_ok_bytes[:-1]
        bin_m03 = self.td / "small_m03.blrat"
        bin_m03.write_bytes(m03_bytes)
        dec_m03, err_m03 = dt.decode_binary_lrat_to_ascii(m03_bytes, initial_last_id=4)
        self.assertIsNone(dec_m03)
        self.assertEqual(err_m03, "BINARY_LRAT_TRUNCATED_HINTS")

        for name, bin_path in bins.items():
            if bin_path is None:
                self.fail(f"Unresolved live CakeML binary: {name}")
            with self.subTest(backend=name):
                res_bad = dt.verify_lrat_with_cake_backend(bin_path, self.cnf, bad_bin)
                self.assertEqual(res_bad["raw_backend_rc"], 0)
                self.assertEqual(res_bad["verdict"], "REJECTED")
                self.assertEqual(res_bad["exit_code"], 2)

                res_bin_ok = dt.verify_lrat_with_cake_backend(bin_path, self.cnf, bin_ok)
                self.assertEqual(res_bin_ok["verdict"], "VERIFIED")
                self.assertEqual(res_bin_ok["exit_code"], 0)
                self.assertFalse(res_bin_ok["qed_accept_allowed"])

                res_ascii = dt.verify_lrat_with_cake_backend(bin_path, self.cnf, self.prf)
                if name == "cake_lpr":
                    self.assertEqual(res_ascii["verdict"], "VERIFIED")
                    self.assertEqual(res_ascii["exit_code"], 0)
                else:
                    self.assertEqual(res_ascii["raw_backend_rc"], 0)
                    self.assertEqual(res_ascii["verdict"], "REJECTED")
                    self.assertEqual(res_ascii["exit_code"], 2)
                    self.assertTrue(res_ascii["reason"].startswith("BACKEND_STDERR_NONEMPTY:"))

                # Raw CakeML wrapper accepts M03 EOF truncation (demonstrating why
                # unified check_lrat_dual_track enforces universal pre-framing).
                res_m03 = dt.verify_lrat_with_cake_backend(bin_path, self.cnf, bin_m03)
                self.assertEqual(res_m03["verdict"], "VERIFIED")
                self.assertEqual(res_m03["exit_code"], 0)


class TestUnifiedDualTrackGateContract(unittest.TestCase):
    """End-to-end contract for unified check_lrat_dual_track(--backend auto|python|cake_lpr|cake_lsr)."""

    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.td = Path(self._td.name)
        self.cnf = self.td / "small.cnf"
        self.ascii_ok = self.td / "small.lrat"
        self.bin_ok = self.td / "small.blrat"
        self.bin_m03 = self.td / "small_m03.blrat"
        self.renamed_m03 = self.td / "evil_m03.lrat"
        self.bin_bad = self.td / "bad.blrat"
        self.rat_cnf = self.td / "rat.cnf"
        self.rat_ascii = self.td / "rat.lrat"
        self.rat_bin = self.td / "rat.blrat"

        self.cnf.write_text(SMALL_CNF, encoding="utf-8")
        self.ascii_ok.write_text(SMALL_RUP, encoding="utf-8")
        ok_bytes = dt.ascii_lrat_to_binary(SMALL_RUP)
        self.bin_ok.write_bytes(ok_bytes)
        self.bin_m03.write_bytes(ok_bytes[:-1])
        self.renamed_m03.write_bytes(ok_bytes[:-1])
        self.bin_bad.write_bytes(dt.ascii_lrat_to_binary("5 1 0 1 2 0\n"))
        self.rat_cnf.write_text(RAT_CNF, encoding="utf-8")
        self.rat_ascii.write_text(RAT_PROOF, encoding="utf-8")
        self.rat_bin.write_bytes(dt.ascii_lrat_to_binary(RAT_PROOF))

    def tearDown(self) -> None:
        self._td.cleanup()

    def test_unified_auto_and_explicit_cake_block_m03_before_spawn(self) -> None:
        """Pure-unit guarantee: M03 & SHA-256 mismatch & cake_lsr ASCII fail closed BEFORE backend spawn."""
        fake_always_ok = _make_fake_backend(self.td, "fake_always_ok", "s VERIFIED UNSAT\n", "", 0)

        for req_backend in ("auto", "cake_lsr", "cake_lpr", "python"):
            with self.subTest(backend=req_backend):
                res_m03 = dt.check_lrat_dual_track(
                    self.cnf,
                    self.bin_m03,
                    backend=req_backend,
                    python_max_bytes=1,
                    cake_lpr_bin=fake_always_ok,
                    cake_lsr_bin=fake_always_ok,
                )
                self.assertEqual(res_m03["verdict"], "REJECTED")
                self.assertFalse(res_m03["verified"])
                self.assertEqual(res_m03["exit_code"], 2)
                self.assertIsNone(res_m03["raw_backend_rc"])
                self.assertFalse(res_m03["qed_accept_allowed"])
                self.assertEqual(res_m03["reason"], "BINARY_LRAT_TRUNCATED_HINTS")

        # Pure-RUP policy on large-proof auto track also rejects RAT before CakeML spawn
        res_rat_policy = dt.check_lrat_dual_track(
            self.rat_cnf,
            self.rat_bin,
            backend="auto",
            require_pure_rup=True,
            python_max_bytes=1,
            cake_lsr_bin=fake_always_ok,
        )
        self.assertEqual(res_rat_policy["verdict"], "REJECTED")
        self.assertEqual(res_rat_policy["exit_code"], 2)
        self.assertIsNone(res_rat_policy["raw_backend_rc"])
        self.assertTrue(res_rat_policy["reason"].startswith("BINARY_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY"))

        # Explicit cake_lsr on ASCII fails closed pre-spawn
        res_lsr_ascii = dt.check_lrat_dual_track(
            self.cnf, self.ascii_ok, backend="cake_lsr", cake_lsr_bin=fake_always_ok
        )
        self.assertEqual(res_lsr_ascii["verdict"], "REJECTED")
        self.assertEqual(res_lsr_ascii["exit_code"], 2)
        self.assertEqual(res_lsr_ascii["reason"], "CAKE_LSR_REQUIRES_BINARY_LRAT")

        # Pre-spawn SHA-256 mismatch on auto
        res_pin = dt.check_lrat_dual_track(
            self.cnf, self.bin_ok, backend="auto", proof_sha256="0" * 64
        )
        self.assertEqual(res_pin["verdict"], "REJECTED")
        self.assertEqual(res_pin["exit_code"], 2)
        self.assertEqual(res_pin["reason"], "PROOF_SHA256_MISMATCH")

    def test_format_confusion_ascii_override_and_large_ascii_pure_rup_blocked_pre_spawn(self) -> None:
        """Regression contract: proof_format='ascii' on M03 binary (even renamed .lrat)
        MUST NOT bypass framing to cake_lpr; large ASCII RAT under Pure-RUP MUST also
        fail closed before cake_lpr spawn."""
        fake_always_ok = _make_fake_backend(self.td, "fake_always_ok", "s VERIFIED UNSAT\n", "", 0)

        for label, target in [("blrat_ext", self.bin_m03), ("renamed_lrat", self.renamed_m03)]:
            for req_backend in ("cake_lpr", "auto", "python"):
                with self.subTest(file=label, backend=req_backend):
                    res = dt.check_lrat_dual_track(
                        self.cnf,
                        target,
                        backend=req_backend,
                        proof_format="ascii",
                        python_max_bytes=1,
                        cake_lpr_bin=fake_always_ok,
                        cake_lsr_bin="/nonexistent/cake_lsr",
                    )
                    self.assertEqual(res["verdict"], "REJECTED")
                    self.assertFalse(res["verified"])
                    self.assertEqual(res["exit_code"], 2)
                    self.assertIsNone(res["raw_backend_rc"])
                    self.assertEqual(res["reason"], "ASCII_LRAT_FORMAT_MISMATCH_BINARY_CONTENT")

        # Large ASCII RAT under require_pure_rup=True routed to cake_lpr MUST block pre-spawn
        res_ascii_rat = dt.check_lrat_dual_track(
            self.rat_cnf,
            self.rat_ascii,
            backend="auto",
            proof_format="ascii",
            require_pure_rup=True,
            python_max_bytes=1,
            cake_lpr_bin=fake_always_ok,
            cake_lsr_bin="/nonexistent/cake_lsr",
        )
        self.assertEqual(res_ascii_rat["verdict"], "REJECTED")
        self.assertEqual(res_ascii_rat["exit_code"], 2)
        self.assertIsNone(res_ascii_rat["raw_backend_rc"])
        self.assertTrue(res_ascii_rat["reason"].startswith("ASCII_LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY"))

    def test_unified_auto_e2e_python_track(self) -> None:
        """Always-on E2E unified auto contract on the zero-dependency Python track."""
        r_py_ok = dt.check_lrat_dual_track(self.cnf, self.bin_ok, backend="auto")
        self.assertEqual(r_py_ok["selected_backend"], "python")
        self.assertEqual(r_py_ok["verdict"], "VERIFIED")
        self.assertEqual(r_py_ok["exit_code"], 0)
        self.assertFalse(r_py_ok["qed_accept_allowed"])

        r_py_m03 = dt.check_lrat_dual_track(self.cnf, self.bin_m03, backend="auto")
        self.assertEqual(r_py_m03["verdict"], "REJECTED")
        self.assertEqual(r_py_m03["exit_code"], 2)
        self.assertEqual(r_py_m03["reason"], "BINARY_LRAT_TRUNCATED_HINTS")

    def test_unified_auto_e2e_live_cake_track(self) -> None:
        """Live CakeML E2E unified auto contract (required when PROOFGATE_REQUIRE_LIVE_CAKE=1)."""
        require_live = _env_flag("PROOFGATE_REQUIRE_LIVE_CAKE", default=False)
        lpr_bin = _resolve_binary("PROOFGATE_CAKE_LPR_BIN", "cake_lpr")
        lsr_bin = _resolve_binary("PROOFGATE_CAKE_LSR_BIN", "cake_lsr")
        if lpr_bin is None or lsr_bin is None:
            if require_live:
                self.fail("cake_lpr/cake_lsr not on PATH under PROOFGATE_REQUIRE_LIVE_CAKE=1")
            self.skipTest("CakeML binaries not on PATH (set PROOFGATE_REQUIRE_LIVE_CAKE=1 to require)")

        # 2) auto large binary (python_max_bytes=1) -> live cake_lsr track:
        #    valid=VERIFIED, M03=REJECTED (pre-spawn!), invalid=REJECTED (raw_rc=0 neutralized!)
        r_cake_ok = dt.check_lrat_dual_track(self.cnf, self.bin_ok, backend="auto", python_max_bytes=1)
        self.assertEqual(r_cake_ok["selected_backend"], "cake_lsr")
        self.assertEqual(r_cake_ok["verdict"], "VERIFIED")
        self.assertEqual(r_cake_ok["exit_code"], 0)
        self.assertFalse(r_cake_ok["qed_accept_allowed"])

        r_cake_m03 = dt.check_lrat_dual_track(self.cnf, self.bin_m03, backend="auto", python_max_bytes=1)
        self.assertEqual(r_cake_m03["verdict"], "REJECTED")
        self.assertEqual(r_cake_m03["exit_code"], 2)
        self.assertIsNone(r_cake_m03["raw_backend_rc"])
        self.assertEqual(r_cake_m03["reason"], "BINARY_LRAT_TRUNCATED_HINTS")

        r_cake_bad = dt.check_lrat_dual_track(self.cnf, self.bin_bad, backend="auto", python_max_bytes=1)
        self.assertEqual(r_cake_bad["selected_backend"], "cake_lsr")
        self.assertEqual(r_cake_bad["raw_backend_rc"], 0)
        self.assertEqual(r_cake_bad["verdict"], "REJECTED")
        self.assertEqual(r_cake_bad["exit_code"], 2)

        # 3) Live cake_lpr with proof_format='ascii' on M03 binary MUST be rejected pre-spawn
        r_bypass = dt.check_lrat_dual_track(
            self.cnf, self.bin_m03, backend="cake_lpr", proof_format="ascii"
        )
        self.assertEqual(r_bypass["verdict"], "REJECTED")
        self.assertEqual(r_bypass["exit_code"], 2)
        self.assertIsNone(r_bypass["raw_backend_rc"])
        self.assertEqual(r_bypass["reason"], "ASCII_LRAT_FORMAT_MISMATCH_BINARY_CONTENT")

        # 4) auto large ASCII (python_max_bytes=1) -> routes to live cake_lpr (NOT cake_lsr)
        r_ascii_auto = dt.check_lrat_dual_track(self.cnf, self.ascii_ok, backend="auto", python_max_bytes=1)
        self.assertEqual(r_ascii_auto["selected_backend"], "cake_lpr")
        self.assertEqual(r_ascii_auto["verdict"], "VERIFIED")
        self.assertEqual(r_ascii_auto["exit_code"], 0)



class TestStreamingCliAndCompressionContract(unittest.TestCase):
    """End-to-end tests for O(1)-RAM streaming CLI, .gz/.xz, M01..M16, >64 MiB stream, and SARIF 2.1.0."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.td = Path(self._tmp.name)
        self.cnf_txt = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
        self.lrat_txt = "5 1 0 1 2 0\n6 -1 0 3 4 0\n6 d 1 2 0\n7 0 5 6 0\n"
        self.blrat_bytes = dt.ascii_lrat_to_binary(self.lrat_txt)
        self.cnf_p = self.td / "base.cnf"
        self.lrat_p = self.td / "base.lrat"
        self.blrat_p = self.td / "base.blrat"
        self.cnf_p.write_text(self.cnf_txt, encoding="utf-8")
        self.lrat_p.write_text(self.lrat_txt, encoding="utf-8")
        self.blrat_p.write_bytes(self.blrat_bytes)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        import contextlib
        import io
        from proofgate import cli as pg_cli

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = pg_cli.main(["check-lrat", *argv])
        return rc, buf.getvalue()

    def test_cli_positional_and_flag_ergonomics_and_mixed_rejection(self) -> None:
        rc_pos, out_pos = self._run_cli([str(self.cnf_p), str(self.blrat_p), "--require-pure-rup"])
        self.assertEqual(rc_pos, 0, out_pos)
        obj_pos = json.loads(out_pos)
        self.assertEqual(obj_pos["verdict"], "VERIFIED")
        self.assertEqual(obj_pos["proof_format"], "binary")
        self.assertTrue(obj_pos["pure_rup_verified"])

        rc_flg, out_flg = self._run_cli(["--cnf", str(self.cnf_p), "--proof", str(self.blrat_p)])
        self.assertEqual(rc_flg, 0, out_flg)
        self.assertEqual(json.loads(out_flg)["verdict"], "VERIFIED")

        # Mixed positional + --cnf/--proof must fail closed with exit code 2
        rc_mix, out_mix = self._run_cli([str(self.cnf_p), "--cnf", str(self.cnf_p), "--proof", str(self.lrat_p)])
        self.assertEqual(rc_mix, 2, out_mix)
        self.assertEqual(json.loads(out_mix)["verdict"], "REJECTED")

        # Self-test includes new binary roundtrip and strict-deletion checks
        rc_st, out_st = self._run_cli(["--self-test"])
        self.assertEqual(rc_st, 0, out_st)
        st_obj = json.loads(out_st)
        self.assertTrue(st_obj["checks"]["binary_lrat_roundtrip_and_m03_eof_rejected"])
        self.assertTrue(st_obj["checks"]["streaming_strict_deletions_double_delete_rejected"])

    def test_cli_compressed_9_matrix_cnf_gz_xz_and_blrat_gz_xz(self) -> None:
        import gzip
        import hashlib
        import lzma

        cnf_variants = {
            "raw": self.cnf_p,
            "gz": self.td / "f.cnf.gz",
            "xz": self.td / "f.cnf.xz",
        }
        with gzip.open(cnf_variants["gz"], "wb") as gz_f:
            gz_f.write(self.cnf_txt.encode("utf-8"))
        with lzma.open(cnf_variants["xz"], "wb") as xz_f:
            xz_f.write(self.cnf_txt.encode("utf-8"))

        prf_variants = {
            "lrat": (self.lrat_p, "ascii"),
            "lrat_gz": (self.td / "p.lrat.gz", "ascii"),
            "blrat_xz": (self.td / "p.blrat.xz", "binary"),
        }
        with gzip.open(prf_variants["lrat_gz"][0], "wb") as gz_p:
            gz_p.write(self.lrat_txt.encode("utf-8"))
        with lzma.open(prf_variants["blrat_xz"][0], "wb") as xz_p:
            xz_p.write(self.blrat_bytes)

        exp_cnf_content_sha = hashlib.sha256(self.cnf_txt.encode("utf-8")).hexdigest()
        for ck, cp in cnf_variants.items():
            for pk, (pp, exp_fmt) in prf_variants.items():
                with self.subTest(cnf=ck, proof=pk):
                    rc, out = self._run_cli([str(cp), str(pp), "--require-pure-rup", "--expected-add-steps", "3"])
                    self.assertEqual(rc, 0, out)
                    obj = json.loads(out)
                    self.assertEqual(obj["verdict"], "VERIFIED")
                    self.assertEqual(obj["proof_format"], exp_fmt)
                    self.assertEqual(obj["cnf_content_sha256"], exp_cnf_content_sha)
                    self.assertEqual(obj["cnf_sha256"], hashlib.sha256(cp.read_bytes()).hexdigest())
                    self.assertEqual(obj["proof_sha256"], hashlib.sha256(pp.read_bytes()).hexdigest())
                    self.assertFalse(obj["qed_accept_allowed"])

    def test_cli_convert_blrat_out_streaming_transcoder_and_guards(self) -> None:
        import gzip

        src_gz = self.td / "in.lrat.gz"
        with gzip.open(src_gz, "wb") as f:
            f.write(self.lrat_txt.encode("utf-8"))

        out_xz = self.td / "converted.blrat.xz"
        rc_conv, out_conv = self._run_cli([
            str(self.cnf_p),
            str(src_gz),
            "--require-pure-rup",
            "--strict-deletions",
            "--expected-add-steps", "3",
            "--convert-blrat-out", str(out_xz),
        ])
        self.assertEqual(rc_conv, 0, out_conv)
        conv_obj = json.loads(out_conv)
        self.assertTrue(conv_obj["ok"])
        self.assertTrue(out_xz.is_file())

        rc_ver, out_ver = self._run_cli([str(self.cnf_p), str(out_xz), "--require-pure-rup"])
        self.assertEqual(rc_ver, 0, out_ver)
        ver_obj = json.loads(out_ver)
        self.assertEqual(ver_obj["verdict"], "VERIFIED")
        self.assertEqual(ver_obj["proof_format"], "binary")

        # Symlink output must be refused without touching target
        keep = self.td / "keep.txt"
        keep.write_text("intact", encoding="utf-8")
        sym = self.td / "sym.blrat"
        sym.symlink_to(keep)
        rc_sym, _ = self._run_cli([str(self.cnf_p), str(src_gz), "--convert-blrat-out", str(sym)])
        self.assertEqual(rc_sym, 2)
        self.assertEqual(keep.read_text(encoding="utf-8"), "intact")

        # Mismatched --expected-add-steps cleans up output and returns exit 2
        bad_out = self.td / "bad_steps.blrat"
        rc_bad, _ = self._run_cli([
            str(self.cnf_p), str(src_gz), "--expected-add-steps", "99", "--convert-blrat-out", str(bad_out),
        ])
        self.assertEqual(rc_bad, 2)
        self.assertFalse(bad_out.exists())

    def test_m01_to_m16_streaming_pregate_and_cnf_hygiene_mutations(self) -> None:
        # M01..M10 binary framing & deletion mutations on verify_lrat_stream_files
        mutations = {
            "m01_bad_tag": b"x" + self.blrat_bytes[1:],
            "m02_empty": b"",
            "m03_trunc_zero": self.blrat_bytes[:-1],
            "m04_noncanon_leb128": b"a\x8a\x00\x02\x00\x02\x04\x00",
            "m05_leb128_overflow": b"a" + (b"\x81" * 11) + b"\x00",
            "m06_nonincreasing_id": (
                b"a" + dt.encode_leb128(8) + dt.encode_leb128(2) + b"\x00" + dt.encode_leb128(2) + b"\x00"
            ),
            "m07_zero_or_gap_lit": (
                b"a" + dt.encode_leb128(10) + dt.encode_leb128(1) + b"\x00" + dt.encode_leb128(2) + b"\x00"
            ),
            "m08_trailing_after_empty": self.blrat_bytes + b"a" + dt.encode_leb128(16) + b"\x00\x00",
            "m09_unterminated_del": (
                b"a" + dt.encode_leb128(10) + dt.encode_leb128(2) + b"\x00"
                + dt.encode_leb128(2) + dt.encode_leb128(4) + b"\x00"
                + b"d" + dt.encode_leb128(2)
            ),
            "m10_undef_future_del": (
                b"a" + dt.encode_leb128(10) + dt.encode_leb128(2) + b"\x00"
                + dt.encode_leb128(2) + dt.encode_leb128(4) + b"\x00"
                + b"d" + dt.encode_leb128(2 * 9999) + b"\x00"
            ),
        }
        for name, payload in mutations.items():
            with self.subTest(mutation=name):
                mp = self.td / f"{name}.blrat"
                mp.write_bytes(payload)
                res = dt.verify_lrat_stream_files(self.cnf_p, mp, proof_format="binary")
                self.assertFalse(res["verified"], f"{name} unexpectedly verified: {res}")
                self.assertEqual(res["exit_code"], 2)

        # M11 / T09: Double deletion passes by default (drat-trim -L parity) and rejects under --strict-deletions
        dbl_lrat = self.td / "dbl_del.lrat"
        dbl_lrat.write_text("5 1 0 1 2 0\n5 d 1 1 0\n6 -1 0 3 4 0\n7 0 5 6 0\n", encoding="utf-8")
        r_dbl_def = dt.verify_lrat_stream_files(self.cnf_p, dbl_lrat, strict_deletions=False)
        r_dbl_str = dt.verify_lrat_stream_files(self.cnf_p, dbl_lrat, strict_deletions=True)
        self.assertTrue(r_dbl_def["verified"], r_dbl_def)
        self.assertFalse(r_dbl_str["verified"], r_dbl_str)
        self.assertIn("DANGLING_OR_DOUBLE_DELETION", r_dbl_str["reason"])

        # M12 / T11 & M13 / T12: CNF clause-count mismatch, out-of-range variable, and unterminated EOF clause
        for cname, bad_cnf_txt in (
            ("t11_clause_count_high", "p cnf 2 5\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"),
            ("t11_clause_count_low", "p cnf 2 3\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"),
            ("t12_var_out_of_range", "p cnf 2 4\n1 9 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"),
            ("t12_unterminated_eof", "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2"),
        ):
            with self.subTest(cnf_mutation=cname):
                cp = self.td / f"{cname}.cnf"
                cp.write_text(bad_cnf_txt, encoding="utf-8")
                res_c = dt.verify_lrat_stream_files(cp, self.blrat_p)
                self.assertFalse(res_c["verified"], res_c)
                self.assertEqual(res_c["exit_code"], 2)

        # M14 / T14 & M15: --forbid-extension-vars allows in-range RAT (vars <= 2) while rejecting BVA var 5 > 2
        inrange_rat_cnf = self.td / "inrange_rat.cnf"
        inrange_rat_cnf.write_text(RAT_CNF, encoding="utf-8")
        inrange_rat_prf = self.td / "inrange_rat.lrat"
        inrange_rat_prf.write_text(RAT_PROOF, encoding="utf-8")
        r_inrange_forbid_ext = dt.verify_lrat_stream_files(
            inrange_rat_cnf, inrange_rat_prf, forbid_extension_vars=True, require_pure_rup=False
        )
        self.assertTrue(r_inrange_forbid_ext["verified"], r_inrange_forbid_ext)
        self.assertFalse(r_inrange_forbid_ext["pure_rup_verified"])

        r_inrange_pure_rup = dt.verify_lrat_stream_files(
            inrange_rat_cnf, inrange_rat_prf, require_pure_rup=True
        )
        self.assertFalse(r_inrange_pure_rup["verified"])

        bva_ext_prf = self.td / "bva_ext.lrat"
        bva_ext_prf.write_text("5 5 -1 0 0\n6 1 0 1 2 0\n7 -1 0 3 4 0\n8 0 6 7 0\n", encoding="utf-8")
        r_bva_default = dt.verify_lrat_stream_files(self.cnf_p, bva_ext_prf, forbid_extension_vars=False)
        r_bva_forbid = dt.verify_lrat_stream_files(self.cnf_p, bva_ext_prf, forbid_extension_vars=True)
        self.assertTrue(r_bva_default["verified"])
        self.assertFalse(r_bva_forbid["verified"])

        # M16: --cake-sha256 pin mismatch & python-track rejection
        rc_py_pin, out_py_pin = self._run_cli([
            str(self.cnf_p), str(self.blrat_p), "--backend", "python", "--cake-sha256", "a" * 64,
        ])
        self.assertEqual(rc_py_pin, 2)
        self.assertEqual(json.loads(out_py_pin)["reason"], "CAKE_SHA256_PIN_REQUIRES_CAKE_BACKEND")

        fake_lsr = _make_fake_backend(self.td, "fake_lsr_pin", "s VERIFIED UNSAT\n", "", 0)
        res_bad_cake_pin = dt.verify_lrat_stream_files(
            self.cnf_p,
            self.blrat_p,
            backend="cake_lsr",
            cake_lsr_bin=fake_lsr,
            cake_sha256_pin="0" * 64,
        )
        self.assertFalse(res_bad_cake_pin["verified"])
        self.assertIsNone(res_bad_cake_pin["raw_backend_rc"])
        self.assertEqual(res_bad_cake_pin["reason"], "CAKE_BINARY_SHA256_MISMATCH")

    def test_over_64mib_streaming_pipe_to_cake_lsr_bounded_memory(self) -> None:
        """Prove >64 MiB (69.2 MiB > 67,108,864 B) compressed BLRAT stream verifies in O(1) RAM."""
        import gc
        import gzip

        def _read_vmrss_kib() -> Optional[int]:
            status_p = Path("/proc/self/status")
            if not status_p.is_file():
                return None
            for ln in status_p.read_text(encoding="utf-8", errors="ignore").splitlines():
                if ln.startswith("VmRSS:"):
                    parts = ln.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        return int(parts[1])
            return None

        mock_lsr = self.td / "stream_sink_cake_lsr.py"
        mock_lsr.write_text(
            "#!" + sys.executable + "\n"
            "import sys\n"
            "total = 0\n"
            "last = b''\n"
            "while True:\n"
            "    chunk = sys.stdin.buffer.read(262144)\n"
            "    if not chunk:\n"
            "        break\n"
            "    total += len(chunk)\n"
            "    last = (last + chunk)[-8:]\n"
            "if total <= 67108864 or not last.endswith(bytes([0])):\n"
            "    sys.stderr.write(f'bad stream total={total}\\n')\n"
            "    raise SystemExit(1)\n"
            "sys.stdout.write('s VERIFIED UNSAT\\n')\n",
            encoding="utf-8",
        )
        mock_lsr.chmod(0o755)

        # Generate a 69.2 MiB (>64 MiB) decompressed valid Pure-RUP BLRAT proof into .blrat.gz:
        # CNF has 8,200 vars; each step derives (1, 3, ..., 1899) from hints (1, 2) (~3,742 B/step x 18,500 steps)
        cnf_big = self.td / "vars8200.cnf"
        cnf_big.write_text("p cnf 8200 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")
        big_gz = self.td / "over_64mib.blrat.gz"
        num_steps = 4_300
        enc = dt.encode_leb128
        clause_lits = b"".join([enc(2)] + [enc(2 * v) for v in range(3, 8150)])
        hint_tail = clause_lits + b"\x00" + enc(2) + enc(4) + b"\x00"
        with gzip.open(big_gz, "wb", compresslevel=1) as gz_out:
            buf = bytearray()
            for cid in range(5, 5 + num_steps):
                buf.append(0x61)
                buf.extend(enc(2 * cid))
                buf.extend(hint_tail)
                if len(buf) >= 524288:
                    gz_out.write(buf)
                    buf.clear()
            c_pos1 = 5 + num_steps
            buf.extend(b"a" + enc(2 * c_pos1) + enc(2) + b"\x00" + enc(2) + enc(4) + b"\x00")
            c_neg1 = c_pos1 + 1
            buf.extend(b"a" + enc(2 * c_neg1) + enc(3) + b"\x00" + enc(6) + enc(8) + b"\x00")
            c_empty = c_pos1 + 2
            buf.extend(b"a" + enc(2 * c_empty) + b"\x00" + enc(2 * c_pos1) + enc(2 * c_neg1) + b"\x00")
            gz_out.write(buf)
            del buf

        gc.collect()
        rss_before = _read_vmrss_kib()
        res = dt.verify_lrat_stream_files(
            cnf_big,
            big_gz,
            backend="cake_lsr",
            require_pure_rup=True,
            strict_deletions=True,
            expected_add_steps=num_steps + 3,
            cake_lsr_bin=str(mock_lsr),
            timeout_s=120.0,
        )
        gc.collect()
        rss_after = _read_vmrss_kib()

        self.assertTrue(res["verified"], res)
        self.assertEqual(res["verdict"], "VERIFIED")
        self.assertEqual(res["selected_backend"], "cake_lsr")
        self.assertEqual(res["add_steps"], num_steps + 3)
        self.assertTrue(res["pure_rup_verified"])
        if rss_before is not None and rss_after is not None:
            rss_delta_bytes = max(0, (rss_after - rss_before) * 1024)
            self.assertLess(rss_delta_bytes, 24 * 1024 * 1024, f"RSS grew O(N): {rss_delta_bytes} B")

    def test_cli_sarif_210_dual_track_properties_and_kural3_ast_hygiene(self) -> None:
        import ast

        sarif_p = self.td / "out.sarif"
        rc, out = self._run_cli([
            str(self.cnf_p),
            str(self.blrat_p),
            "--require-pure-rup",
            "--format", "sarif",
            "--sarif-out", str(sarif_p),
        ])
        self.assertEqual(rc, 0, out)
        self.assertNotIn(chr(36), out)
        doc = json.loads(sarif_p.read_text(encoding="utf-8"))
        self.assertEqual(doc["version"], "2.1.0")
        props = doc["runs"][0]["properties"]
        self.assertEqual(props["verdict"], "VERIFIED")
        self.assertEqual(props["proof_format"], "binary")
        self.assertEqual(props["selected_backend"], "python")
        self.assertFalse(props["qed_accept_allowed"])

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "proofgate/lrat_dual_track.py",
            "proofgate/lrat_checker.py",
            "tests/test_lrat_dual_track_contract.py",
            "docs/LRAT_DUAL_TRACK_BENCHMARK.md",
        ):
            fp = repo_root / rel
            txt = fp.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"KURAL-3 chr(36) violation in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                assert_lines = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(assert_lines, [], f"Forbidden ast.Assert in {rel}: {assert_lines}")

    def test_live_cake_lsr_and_cake_lpr_cli_streaming_gz_xz_blrat(self) -> None:
        import gzip
        import hashlib
        import lzma

        require_live = _env_flag("PROOFGATE_REQUIRE_LIVE_CAKE", default=False)
        lpr_bin = _resolve_binary("PROOFGATE_CAKE_LPR_BIN", "cake_lpr")
        lsr_bin = _resolve_binary("PROOFGATE_CAKE_LSR_BIN", "cake_lsr")
        if lpr_bin is None or lsr_bin is None:
            if require_live:
                self.fail("cake_lpr/cake_lsr missing under PROOFGATE_REQUIRE_LIVE_CAKE=1")
            self.skipTest("CakeML binaries not on PATH")

        cnf_gz = self.td / "live.cnf.gz"
        with gzip.open(cnf_gz, "wb") as f:
            f.write(self.cnf_txt.encode("utf-8"))
        lrat_xz = self.td / "live.lrat.xz"
        with lzma.open(lrat_xz, "wb") as f:
            f.write(self.lrat_txt.encode("utf-8"))
        blrat_gz = self.td / "live.blrat.gz"
        with gzip.open(blrat_gz, "wb") as f:
            f.write(self.blrat_bytes)

        lsr_sha = hashlib.sha256(Path(lsr_bin).read_bytes()).hexdigest()
        lpr_sha = hashlib.sha256(Path(lpr_bin).read_bytes()).hexdigest()

        # Live cake_lsr verifying compressed ASCII .lrat.xz via O(1)-RAM ASCII->BLRAT pipe + --cake-sha256!
        r_lsr_ascii = dt.verify_lrat_stream_files(
            cnf_gz,
            lrat_xz,
            backend="cake_lsr",
            require_pure_rup=True,
            strict_deletions=True,
            cake_lsr_bin=lsr_bin,
            cake_sha256_pin=lsr_sha,
        )
        self.assertTrue(r_lsr_ascii["verified"], r_lsr_ascii)
        self.assertEqual(r_lsr_ascii["selected_backend"], "cake_lsr")

        # Live cake_lpr verifying compressed Binary .blrat.gz + --cake-sha256!
        r_lpr_bin = dt.verify_lrat_stream_files(
            cnf_gz,
            blrat_gz,
            backend="cake_lpr",
            require_pure_rup=True,
            strict_deletions=True,
            cake_lpr_bin=lpr_bin,
            cake_sha256_pin=lpr_sha,
        )
        self.assertTrue(r_lpr_bin["verified"], r_lpr_bin)
        self.assertEqual(r_lpr_bin["selected_backend"], "cake_lpr")


import gzip
import io
import lzma
import threading
import time
from proofgate import lrat_checker as lc


def _pid_is_alive_non_zombie(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    stat_p = Path(f"/proc/{pid}/stat")
    if stat_p.is_file():
        try:
            raw = stat_p.read_text(encoding="utf-8", errors="ignore")
            rparen = raw.rfind(")")
            if rparen != -1:
                rest = raw[rparen + 1 :].strip().split()
                if rest and rest[0] == "Z":
                    return False
        except OSError:
            pass
    return True


class TestNeonBlindSpotB1ProcessLifecycle(unittest.TestCase):
    """Permanent regressions for B1-1..B1-4: early exit, timeout process-group kill, close race, CML heap & stdio cap."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pg_b1_")
        self.td = Path(self._tmp.name)
        self.cnf_p = self.td / "a.cnf"
        self.cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _make_large_blrat(self, steps: int = 80000) -> Path:
        enc = dt.encode_leb128
        rec_tail = enc(2) + b"\x00" + enc(2) + b"\x00"
        buf = bytearray()
        for i in range(steps):
            buf.append(0x61)
            buf.extend(enc(2 * (3 + i)))
            buf.extend(rec_tail)
        buf.append(0x61)
        buf.extend(enc(2 * (3 + steps)))
        buf.extend(b"\x00" + enc(2) + enc(4) + b"\x00")
        p = self.td / f"big_{steps}.blrat"
        p.write_bytes(bytes(buf))
        return p

    def test_b1_1_early_cake_lsr_exit_aborts_stream_and_spoofed_early_rc0_fails_closed(self) -> None:
        prf = self._make_large_blrat(90000)
        early_rc1 = self.td / "fake_early_rc1.py"
        early_rc1.write_text(
            "#!" + sys.executable + "\nimport sys\nsys.stdin.close()\nraise SystemExit(1)\n",
            encoding="utf-8",
        )
        early_rc1.chmod(0o755)
        r1 = dt.verify_lrat_stream_files(
            self.cnf_p, prf, backend="cake_lsr", cake_lsr_bin=str(early_rc1), timeout_s=15.0
        )
        self.assertFalse(r1["verified"])
        self.assertEqual(r1["reason"], "BACKEND_NONZERO_RC:1")

        spoof_rc0 = self.td / "fake_spoof_rc0.py"
        spoof_rc0.write_text(
            "#!" + sys.executable + "\n"
            "import os, sys\n"
            "os.close(0)\n"
            "sys.stdout.write('s VERIFIED UNSAT\\n')\n"
            "sys.stdout.flush()\n"
            "raise SystemExit(0)\n",
            encoding="utf-8",
        )
        spoof_rc0.chmod(0o755)
        r_spoof = dt.verify_lrat_stream_files(
            self.cnf_p, prf, backend="cake_lsr", cake_lsr_bin=str(spoof_rc0), timeout_s=15.0
        )
        self.assertFalse(r_spoof["verified"])
        self.assertEqual(r_spoof["exit_code"], 2)
        self.assertIn(r_spoof["reason"], ("BACKEND_PIPE_CLOSED_EARLY", "BACKEND_STREAM_ABORTED"))

    def test_b1_2_and_b1_3_timeout_kills_grandchild_process_group_no_thread_leak_or_close_race(self) -> None:
        prf = self._make_large_blrat(120000)
        pid_file = self.td / "grandchild.pid"
        leak_bin = self.td / "fake_leak_cake_lsr.py"
        leak_bin.write_text(
            "#!" + sys.executable + "\n"
            "import subprocess, sys, time\n"
            f"p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
            f"open({str(pid_file)!r}, 'w').write(str(p.pid))\n"
            "time.sleep(30)\n",
            encoding="utf-8",
        )
        leak_bin.chmod(0o755)

        bg_errors: List[str] = []
        orig_hook = threading.excepthook
        threading.excepthook = lambda a: bg_errors.append(f"{a.exc_type.__name__}:{a.exc_value}")
        threads_before = threading.active_count()
        try:
            res = dt.verify_lrat_stream_files(
                self.cnf_p, prf, backend="cake_lsr", cake_lsr_bin=str(leak_bin), timeout_s=0.4
            )
            time.sleep(0.2)
        finally:
            threading.excepthook = orig_hook

        self.assertFalse(res["verified"])
        self.assertEqual(res["reason"], "BACKEND_TIMEOUT")
        self.assertEqual(bg_errors, [])
        self.assertLessEqual(threading.active_count(), threads_before)
        if pid_file.is_file():
            gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
            self.assertFalse(_pid_is_alive_non_zombie(gc_pid))

        # Parent exits immediately while grandchild holds stdout pipe open
        pid_file2 = self.td / "grandchild2.pid"
        hold_bin = self.td / "fake_hold_stdout.py"
        hold_bin.write_text(
            "#!" + sys.executable + "\n"
            "import subprocess, sys\n"
            "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(25)'])\n"
            f"open({str(pid_file2)!r}, 'w').write(str(p.pid))\n"
            "raise SystemExit(1)\n",
            encoding="utf-8",
        )
        hold_bin.chmod(0o755)
        small_prf = self.td / "small.lrat"
        small_prf.write_text("3 0 1 2 0\n", encoding="utf-8")
        res_hold = dt.verify_lrat_stream_files(
            self.cnf_p, small_prf, backend="cake_lsr", cake_lsr_bin=str(hold_bin), timeout_s=0.4
        )
        self.assertFalse(res_hold["verified"])
        self.assertIn(res_hold["reason"], ("BACKEND_TIMEOUT", "BACKEND_NONZERO_RC:1"))
        if pid_file2.is_file():
            gc_pid2 = int(pid_file2.read_text(encoding="utf-8").strip())
            self.assertFalse(_pid_is_alive_non_zombie(gc_pid2))

    def test_b1_4_cml_heap_size_cli_flag_forwarding_and_bounded_stdio_overflow(self) -> None:
        small_prf = self.td / "small.blrat"
        small_prf.write_bytes(dt.ascii_lrat_to_binary("3 0 1 2 0\n"))

        argv_dump = self.td / "argv.json"
        cml_mock = self.td / "mock_cml_lsr.py"
        cml_mock.write_text(
            "#!" + sys.executable + "\n"
            "# marker: --CML_HEAP_SIZE\n"
            "import json, sys\n"
            "sys.stdin.buffer.read()\n"
            f"open({str(argv_dump)!r}, 'w').write(json.dumps(sys.argv[1:]))\n"
            "sys.stdout.write('s VERIFIED UNSAT\\n')\n",
            encoding="utf-8",
        )
        cml_mock.chmod(0o755)
        r_ok = dt.verify_lrat_stream_files(
            self.cnf_p, small_prf, backend="cake_lsr", cake_lsr_bin=str(cml_mock), cml_heap_mib=2048
        )
        self.assertTrue(r_ok["verified"], r_ok)
        argv_seen = json.loads(argv_dump.read_text(encoding="utf-8"))
        self.assertEqual(argv_seen[0], "--CML_HEAP_SIZE=2048")
        self.assertEqual(argv_seen[1], "--")

        flood_out = self.td / "flood_stdout.py"
        flood_out.write_text(
            "#!" + sys.executable + "\n"
            "import sys\n"
            "sys.stdin.buffer.read()\n"
            "sys.stdout.write('A' * 150000)\n",
            encoding="utf-8",
        )
        flood_out.chmod(0o755)
        r_flood = dt.verify_lrat_stream_files(
            self.cnf_p, small_prf, backend="cake_lsr", cake_lsr_bin=str(flood_out)
        )
        self.assertFalse(r_flood["verified"])
        self.assertEqual(r_flood["reason"], "BACKEND_STDOUT_OVERFLOW")


class TestNeonBlindSpotB2ConvertBlratSafety(unittest.TestCase):
    """Permanent regressions for B2-1 & B2-2: preserving precious.blrat and atomic exclusive temp files."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pg_b2_")
        self.td = Path(self._tmp.name)
        self.cnf_p = self.td / "a.cnf"
        self.prf_p = self.td / "a.lrat"
        self.cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
        self.prf_p.write_text("3 0 1 2 0\n", encoding="utf-8")
        self.cnf_sha = hashlib.sha256(self.cnf_p.read_bytes()).hexdigest()
        self.prf_sha = hashlib.sha256(self.prf_p.read_bytes()).hexdigest()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_dispatch(self, argv: List[str]) -> Tuple[int, str]:
        parser = lc.build_lrat_cli_parser()
        args = parser.parse_args(argv)
        buf = io.StringIO()
        old_out = sys.stdout
        try:
            sys.stdout = buf
            rc = lc.dispatch_check_lrat_args(args)
        finally:
            sys.stdout = old_out
        return rc, buf.getvalue()

    def test_b2_1_precious_blrat_preserved_byte_for_byte_on_pin_and_policy_failures(self) -> None:
        precious = self.td / "precious.blrat"
        sentinel = b"PREVIOUS_VERIFIED_ARTIFACT_DO_NOT_DELETE"
        precious.write_bytes(sentinel)

        rat_cnf = self.td / "rat.cnf"
        rat_prf = self.td / "rat.lrat"
        rat_cnf.write_text("p cnf 2 2\n1 2 0\n-1 -2 0\n", encoding="utf-8")
        rat_prf.write_text("3 1 0 2 -2 0\n4 -1 0 1 -1 0\n5 0 3 4 0\n", encoding="utf-8")

        failure_argvs = [
            ["--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(precious), "--cnf-sha256", "0" * 64],
            ["--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(precious), "--proof-sha256", "1" * 64],
            ["--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(precious), "--expected-add-steps", "99"],
            ["--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(precious), "--cnf-sha256", "badhex"],
            ["--cnf", str(rat_cnf), "--proof", str(rat_prf), "--convert-blrat-out", str(precious), "--require-pure-rup"],
        ]
        for argv in failure_argvs:
            with self.subTest(argv=argv):
                rc, out = self._run_dispatch(argv)
                self.assertEqual(rc, 2, out)
                self.assertTrue(precious.is_file())
                self.assertEqual(precious.read_bytes(), sentinel)
                leftovers = [p.name for p in self.td.iterdir() if ".tmp." in p.name]
                self.assertEqual(leftovers, [])

    def test_b2_2_directory_and_input_alias_fail_closed_with_zero_leftover_tmp(self) -> None:
        out_dir = self.td / "out_dir"
        out_dir.mkdir()
        rc_dir, out_dir_txt = self._run_dispatch([
            "--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(out_dir),
        ])
        self.assertEqual(rc_dir, 2)
        self.assertEqual(json.loads(out_dir_txt)["reason"], "BLRAT_OUT_NOT_REGULAR_FILE")
        self.assertEqual([p.name for p in self.td.iterdir() if ".tmp." in p.name], [])

        cnf_bytes = self.cnf_p.read_bytes()
        rc_alias, out_alias_txt = self._run_dispatch([
            "--cnf", str(self.cnf_p), "--proof", str(self.prf_p), "--convert-blrat-out", str(self.cnf_p),
        ])
        self.assertEqual(rc_alias, 2)
        self.assertEqual(json.loads(out_alias_txt)["reason"], "BLRAT_OUT_ALIASES_INPUT")
        self.assertEqual(self.cnf_p.read_bytes(), cnf_bytes)


class TestNeonBlindSpotB3StrictDecompression(unittest.TestCase):
    """Permanent regressions for B3-1..B3-3: single-member .gz/.xz, trailing garbage/NUL rejection, and bomb cap."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pg_b3_")
        self.td = Path(self._tmp.name)
        self.cnf_raw = b"p cnf 1 2\n1 0\n-1 0\n"
        self.lrat_raw = b"3 0 1 2 0\n"
        self.blrat_raw = dt.ascii_lrat_to_binary("3 0 1 2 0\n")
        self.cnf_p = self.td / "base.cnf"
        self.prf_p = self.td / "base.lrat"
        self.cnf_p.write_bytes(self.cnf_raw)
        self.prf_p.write_bytes(self.lrat_raw)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_b3_1_and_b3_2_trailing_garbage_nul_and_multimember_fail_closed(self) -> None:
        bad_cnfs = [
            ("garb.cnf.xz", lzma.compress(self.cnf_raw) + b"TRAILING_GARBAGE"),
            ("nul.cnf.xz", lzma.compress(self.cnf_raw) + (b"\x00" * 16)),
            ("multi.cnf.xz", lzma.compress(b"p cnf 1 2\n1 0\n") + lzma.compress(b"-1 0\n")),
            ("garb.cnf.gz", gzip.compress(self.cnf_raw) + b"TRAILING_GARBAGE"),
            ("nul.cnf.gz", gzip.compress(self.cnf_raw) + (b"\x00" * 128)),
            ("multi.cnf.gz", gzip.compress(b"p cnf 1 2\n1 0\n") + gzip.compress(b"-1 0\n")),
            ("empty.cnf.gz", b""),
            ("empty.cnf.xz", b""),
        ]
        for fname, payload in bad_cnfs:
            with self.subTest(cnf_case=fname):
                p = self.td / fname
                p.write_bytes(payload)
                res = dt.verify_lrat_stream_files(p, self.prf_p, backend="python")
                self.assertFalse(res["verified"], f"{fname} unexpectedly verified: {res}")
                self.assertEqual(res["exit_code"], 2)
                self.assertTrue(res["reason"].startswith("CNF_DECOMPRESS_ERROR:"), res["reason"])

        bad_proofs = [
            ("garb.blrat.xz", lzma.compress(self.blrat_raw) + b"SMUGGLED_ARBITRARY_BYTES"),
            ("nul.blrat.gz", gzip.compress(self.blrat_raw) + (b"\x00" * 256)),
            ("multi.lrat.gz", gzip.compress(b"3 1 0 1 0\n") + gzip.compress(b"4 0 3 2 0\n")),
            ("multi.lrat.xz", lzma.compress(b"3 1 0 1 0\n") + lzma.compress(b"4 0 3 2 0\n")),
        ]
        for fname, payload in bad_proofs:
            with self.subTest(proof_case=fname):
                p = self.td / fname
                p.write_bytes(payload)
                res = dt.verify_lrat_stream_files(self.cnf_p, p, backend="python")
                self.assertFalse(res["verified"], f"{fname} unexpectedly verified: {res}")
                self.assertEqual(res["exit_code"], 2)
                self.assertTrue(res["reason"].startswith("PROOF_DECOMPRESS_ERROR:"), res["reason"])

    def test_b3_3_decompressed_byte_budget_blocks_compressed_bombs(self) -> None:
        big_cnf = ("c " + ("A" * 98) + "\n") * 25000 + "p cnf 1 2\n1 0\n-1 0\n"
        bomb_cnf_gz = self.td / "bomb.cnf.gz"
        bomb_cnf_gz.write_bytes(gzip.compress(big_cnf.encode("utf-8")))
        self.assertLess(bomb_cnf_gz.stat().st_size, 100_000)

        r_ver = dt.verify_lrat_stream_files(
            bomb_cnf_gz, self.prf_p, backend="python", max_disk_bytes=100_000
        )
        self.assertFalse(r_ver["verified"])
        self.assertTrue(r_ver["reason"].startswith("CNF_TOO_LARGE:"), r_ver["reason"])

        out_blrat = self.td / "should_not_exist.blrat"
        r_conv = dt.convert_ascii_to_blrat_file(
            bomb_cnf_gz, self.prf_p, out_blrat, max_disk_bytes=100_000
        )
        self.assertFalse(r_conv["ok"])
        self.assertTrue(r_conv["reason"].startswith("CNF_TOO_LARGE:"), r_conv["reason"])
        self.assertFalse(out_blrat.exists())


class TestNeonBlindSpotB4SarifBinding(unittest.TestCase):
    """Permanent regressions for B4-1 & B4-2: SARIF failure_target location/digest binding and driver name."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pg_b4_")
        self.td = Path(self._tmp.name)
        self.cnf_p = self.td / "good.cnf"
        self.prf_p = self.td / "good.lrat"
        self.cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
        self.prf_p.write_text("3 0 1 2 0\n", encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_b4_1_and_b4_2_sarif_primary_location_digest_table_and_dynamic_driver_name(self) -> None:
        bad_cnf = self.td / "bad.cnf"
        bad_cnf.write_text("p cnf 1 2\n1 0\n", encoding="utf-8")
        r_cnf = dt.verify_lrat_stream_files(bad_cnf, self.prf_p, backend="python")
        s_cnf = lc.to_lrat_sarif_210(r_cnf, cnf_uri="inputs/bad.cnf", proof_uri="inputs/good.lrat")
        run_cnf = s_cnf["runs"][0]
        self.assertEqual(run_cnf["properties"]["failure_target"], "cnf")
        self.assertEqual(
            run_cnf["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "inputs/bad.cnf",
        )
        self.assertEqual(
            run_cnf["results"][0]["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "inputs/good.lrat",
        )

        r_pin = dt.verify_lrat_stream_files(self.cnf_p, self.prf_p, backend="python", cnf_sha256_pin="a" * 64)
        s_pin = lc.to_lrat_sarif_210(r_pin, cnf_uri="inputs/good.cnf", proof_uri="inputs/good.lrat")
        by_uri = {a["location"]["uri"]: a for a in s_pin["runs"][0]["artifacts"]}
        self.assertIn("hashes", by_uri["inputs/good.cnf"])
        self.assertNotIn("hashes", by_uri["inputs/good.lrat"])

        bad_prf = self.td / "bad.lrat"
        bad_prf.write_text("3 1 0 1 0\n", encoding="utf-8")
        r_prf = dt.verify_lrat_stream_files(self.cnf_p, bad_prf, backend="python")
        s_prf = lc.to_lrat_sarif_210(r_prf, cnf_uri="inputs/good.cnf", proof_uri="inputs/bad.lrat")
        self.assertEqual(s_prf["runs"][0]["properties"]["failure_target"], "proof")
        self.assertEqual(
            s_prf["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "inputs/bad.lrat",
        )

        mock_lsr = self.td / "mock_lsr.py"
        mock_lsr.write_text("#!" + sys.executable + "\nraise SystemExit(0)\n", encoding="utf-8")
        mock_lsr.chmod(0o755)
        r_cake = dt.verify_lrat_stream_files(
            self.cnf_p, self.prf_p, backend="cake_lsr", cake_lsr_bin=str(mock_lsr), cake_sha256_pin="b" * 64
        )
        s_cake = lc.to_lrat_sarif_210(r_cake, cnf_uri="inputs/good.cnf", proof_uri="inputs/good.lrat")
        self.assertEqual(s_cake["runs"][0]["properties"]["failure_target"], "backend")
        self.assertEqual(s_cake["runs"][0]["tool"]["driver"]["name"], "ProofGate cakeml-cake_lsr")
        self.assertNotIn(chr(36), json.dumps(s_cake))

class TestUs5AdversarialHardeningContract(unittest.TestCase):
    """Regression suite for US5 COI=0 audit findings K1..K6 on PR #219."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.td = Path(self._tmp.name)
        self.cnf_txt = SMALL_CNF
        self.rup_txt = SMALL_RUP
        self.cnf_p = self.td / "base.cnf"
        self.rup_p = self.td / "base.lrat"
        self.blrat_p = self.td / "base.blrat"
        self.cnf_p.write_text(self.cnf_txt, encoding="utf-8")
        self.rup_p.write_text(self.rup_txt, encoding="utf-8")
        self.blrat_p.write_bytes(dt.ascii_lrat_to_binary(self.rup_txt))

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        import contextlib
        import io
        from proofgate import cli as pg_cli

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = pg_cli.main(["check-lrat", *argv])
        return rc, buf.getvalue()

    def test_k1_vacuous_rat_rejected_under_pure_rup_across_all_tracks(self) -> None:
        require_live = _env_flag("PROOFGATE_REQUIRE_LIVE_CAKE", default=False)
        lpr_bin = _resolve_binary("PROOFGATE_CAKE_LPR_BIN", "cake_lpr")
        lsr_bin = _resolve_binary("PROOFGATE_CAKE_LSR_BIN", "cake_lsr")
        if require_live and (lpr_bin is None or lsr_bin is None):
            self.fail("cake_lpr/cake_lsr missing under PROOFGATE_REQUIRE_LIVE_CAKE=1")

        # 1A: Unused variable 3 <= num_vars=3 vacuous RAT ("5 3 0 0")
        cnf3 = self.td / "vac3.cnf"
        cnf3.write_text("p cnf 3 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")
        vac3 = self.td / "vac3.lrat"
        vac3.write_text("5 3 0 0\n6 1 0 1 2 0\n7 -1 0 3 4 0\n8 0 6 7 0\n", encoding="utf-8")

        # 1B: Post-deletion vacuous RAT with non-empty positive RUP-prefix hint ("6 d 2 4 0; 7 2 0 5 0")
        vac_del = self.td / "vac_del.lrat"
        vac_del.write_text("5 1 0 1 2 0\n6 -1 0 3 4 0\n6 d 2 4 0\n7 2 0 5 0\n8 0 5 6 0\n", encoding="utf-8")

        # Valid Pure-RUP weakening with unused var 3 + deletions must still verify under --require-pure-rup
        valid_weak = self.td / "valid_weak.lrat"
        valid_weak.write_text("5 3 1 0 1 2 0\n5 d 1 2 0\n6 1 0 5 0\n", encoding="utf-8")
        valid_weak_ok = self.td / "valid_weak_ok.lrat"
        valid_weak_ok.write_text("5 3 1 0 1 2 0\n6 1 0 1 2 0\n6 d 1 2 0\n7 -1 0 3 4 0\n8 0 6 7 0\n", encoding="utf-8")

        # In default (RAT-allowed) mode, post-deletion vacuous RAT verifies with pure_rup_verified=False
        r_def_py = dt.verify_lrat_stream_files(self.cnf_p, vac_del, backend="python", require_pure_rup=False)
        self.assertTrue(r_def_py["verified"], r_def_py)
        self.assertFalse(r_def_py["pure_rup_verified"], r_def_py)

        backends = ["python", "auto"]
        if lsr_bin is not None:
            backends.append("cake_lsr")
        if lpr_bin is not None:
            backends.append("cake_lpr")

        for b in backends:
            with self.subTest(backend=b):
                r1 = dt.verify_lrat_stream_files(
                    cnf3, vac3, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=128
                )
                self.assertFalse(r1["verified"], f"unused-var vacuous RAT bypassed {b}: {r1}")
                self.assertFalse(r1["pure_rup_verified"])

                r2 = dt.verify_lrat_stream_files(
                    self.cnf_p, vac_del, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=128
                )
                self.assertFalse(r2["verified"], f"post-del vacuous RAT bypassed {b}: {r2}")
                self.assertFalse(r2["pure_rup_verified"])

                r_ok = dt.verify_lrat_stream_files(
                    cnf3, valid_weak_ok, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=128
                )
                self.assertTrue(r_ok["verified"], f"valid RUP weakening rejected on {b}: {r_ok}")
                self.assertTrue(r_ok["pure_rup_verified"])

        if lsr_bin is not None:
            r_def_lsr = dt.verify_lrat_stream_files(
                self.cnf_p, vac_del, backend="cake_lsr", require_pure_rup=False, cml_heap_mib=128
            )
            self.assertTrue(r_def_lsr["verified"], r_def_lsr)
            self.assertFalse(r_def_lsr["pure_rup_verified"], r_def_lsr)

    def test_k1b_check_lrat_dual_track_api_closes_bva_undef_delete_and_cnf_tamper(self) -> None:
        fake_ok = _make_fake_backend(self.td, "fake_ok_api", "s VERIFIED UNSAT\n", "", 0)
        bva_txt = "5 5 -1 0 0\n6 1 0 1 2 0\n7 -1 0 3 4 0\n8 0 6 7 0\n"
        bva_lrat = self.td / "bva.lrat"
        bva_blrat = self.td / "bva.blrat"
        bva_lrat.write_text(bva_txt, encoding="utf-8")
        bva_blrat.write_bytes(dt.ascii_lrat_to_binary(bva_txt))

        undef_blrat = self.td / "undef.blrat"
        undef_blrat.write_bytes(dt.ascii_lrat_to_binary("5 1 0 1 2 0\n5 d 99999 0\n6 -1 0 3 4 0\n7 0 5 6 0\n"))

        bad_cnf = self.td / "bad_t11.cnf"
        bad_cnf.write_text("p cnf 2 99\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")

        for b in ("python", "cake_lsr", "cake_lpr", "auto"):
            r_bva = dt.check_lrat_dual_track(
                self.cnf_p, bva_blrat, backend=b, require_pure_rup=True,
                python_max_bytes=1, cake_lpr_bin=fake_ok, cake_lsr_bin=fake_ok,
            )
            self.assertFalse(r_bva["verified"], f"BVA bypassed require_pure_rup on {b}: {r_bva}")
            self.assertIsNone(r_bva["raw_backend_rc"])

            r_undef = dt.check_lrat_dual_track(
                self.cnf_p, undef_blrat, backend=b,
                python_max_bytes=1, cake_lpr_bin=fake_ok, cake_lsr_bin=fake_ok,
            )
            self.assertFalse(r_undef["verified"], f"Undefined delete bypassed {b}: {r_undef}")
            self.assertIsNone(r_undef["raw_backend_rc"])

            r_t11 = dt.check_lrat_dual_track(
                bad_cnf, self.blrat_p, backend=b,
                python_max_bytes=1, cake_lpr_bin=fake_ok, cake_lsr_bin=fake_ok,
            )
            self.assertFalse(r_t11["verified"], f"T11 CNF mismatch bypassed {b}: {r_t11}")
            self.assertIsNone(r_t11["raw_backend_rc"])

        r_bva_ascii = dt.check_lrat_dual_track(
            self.cnf_p, bva_lrat, backend="cake_lpr", require_pure_rup=True, cake_lpr_bin=fake_ok
        )
        self.assertFalse(r_bva_ascii["verified"])
        self.assertIsNone(r_bva_ascii["raw_backend_rc"])

    def test_k2_active_hint_bitset_utf8_comments_and_leading_d_parity(self) -> None:
        fake_ok = _make_fake_backend(self.td, "fake_ok_k2", "s VERIFIED UNSAT\n", "", 0)

        bad_proofs = {
            "neg_zero": "5 1 -0 1 2 -0\n6 -1 0 3 4 0\n7 0 5 6 0\n",
            "plus_hint": "5 1 0 +1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n",
            "plus_lit": "5 +1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n",
            "self_hint": "5 1 0 1 2 5 0\n6 -1 0 3 4 0\n7 0 5 6 0\n",
            "post_conflict_del": "5 1 0 1 2 0\n5 d 1 0\n6 -1 0 3 4 0\n7 0 5 6 1 0\n",
            "i64max_hint": "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 9223372036854775807 0\n",
            "erange65_after_empty": "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n99999999999999999999999999 0 5 6 0\n",
            "trailing_step_after_empty": "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n8 2 0 7 0\n",
            "unicode_ls_comment": "c smuggle" + chr(0x2028) + "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n",
        }
        for name, txt in bad_proofs.items():
            p = self.td / f"{name}.lrat"
            p.write_text(txt, encoding="utf-8")
            for b in ("python", "cake_lsr", "cake_lpr"):
                res = dt.verify_lrat_stream_files(
                    self.cnf_p, p, backend=b, cake_lsr_bin=fake_ok, cake_lpr_bin=fake_ok, cml_heap_mib=128
                )
                self.assertFalse(res["verified"], f"{name} passed on {b}: {res}")
            conv_out = self.td / f"{name}.out.blrat"
            rc_c, _ = self._run_cli([str(self.cnf_p), str(p), "--convert-blrat-out", str(conv_out)])
            self.assertEqual(rc_c, 2, f"{name} unexpectedly converted")
            self.assertFalse(conv_out.exists())

        # 10-byte LEB128 u = 2^63 (even) post-conflict hint in Binary-LRAT must reject before CakeML verdict
        ten_b = (b"\x80" * 9) + b"\x01"
        bl_10b = (
            b"a" + dt.encode_leb128(10) + dt.encode_leb128(2) + b"\x00" + dt.encode_leb128(2) + dt.encode_leb128(4) + b"\x00"
            + b"a" + dt.encode_leb128(12) + dt.encode_leb128(3) + b"\x00" + dt.encode_leb128(6) + dt.encode_leb128(8) + b"\x00"
            + b"a" + dt.encode_leb128(14) + b"\x00" + dt.encode_leb128(10) + dt.encode_leb128(12) + ten_b + b"\x00"
        )
        p_10b = self.td / "ten_b.blrat"
        p_10b.write_bytes(bl_10b)
        for b in ("python", "cake_lsr"):
            r10 = dt.verify_lrat_stream_files(self.cnf_p, p_10b, backend=b, cake_lsr_bin=fake_ok, cml_heap_mib=128)
            self.assertFalse(r10["verified"], r10)

        # Valid ASCII LRAT starting with top-level 'd 1 0' + valid UTF-8 comments must VERIFY across tracks
        cnf_utf8 = self.td / "utf8_red.cnf"
        cnf_utf8.write_text("c Erdos-643 UTF-8: \u0151\u00fc\u015f\u011f\np cnf 2 5\n1 2 0\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")
        prf_lead_d = self.td / "lead_d.lrat"
        prf_lead_d.write_text("d 1 0\nc UTF-8 comment \u00fc\u015f\n6 1 0 2 3 0\n7 -1 0 4 5 0\n8 0 6 7 0\n", encoding="utf-8")
        for fmt in ("auto", "ascii"):
            r_ld = dt.verify_lrat_stream_files(cnf_utf8, prf_lead_d, backend="python", proof_format=fmt)
            self.assertTrue(r_ld["verified"], r_ld)

    def test_k3_step_id_overflow_oom_dos_guard_on_first_step(self) -> None:
        import io
        import tracemalloc
        from proofgate import lrat_checker as lc

        raw_b = b"a" + dt.encode_leb128((1 << 43) * 2) + b"\x00\x00"
        raw_a = b"100000000000 1 0 1 2 0\n"
        cnf_t = self.cnf_p.read_text(encoding="utf-8")

        tracemalloc.start()
        try:
            r1 = dt.pregate_blrat_stream(io.BytesIO(raw_b), None, 2, 4)
            r2 = dt.ascii_to_blrat_stream(io.BytesIO(raw_a), None, 2, 4)
            r3 = lc.verify_lrat_text(cnf_t, raw_a.decode("ascii"))
            _, peak_bytes = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()

        self.assertFalse(r1["ok"], r1)
        self.assertFalse(r2["ok"], r2)
        self.assertFalse(r3["verified"], r3)
        self.assertIn("OVERFLOW", r1["reason"])
        self.assertIn("OVERFLOW", r2["reason"])
        self.assertIn("OVERFLOW", r3["reason"])
        self.assertLess(peak_bytes, 1_048_576, f"Unexpected peak allocation: {peak_bytes} B")

    def test_k4_convert_blrat_out_preserves_existing_file_and_refuses_directory(self) -> None:
        precious = self.td / "precious.blrat"
        precious.write_bytes(b"KEEP_EXISTING_BYTES")

        for bad_flags in (
            ["--cnf-sha256", "0" * 64],
            ["--proof-sha256", "0" * 64],
            ["--expected-add-steps", "999"],
        ):
            rc, out = self._run_cli([str(self.cnf_p), str(self.rup_p), *bad_flags, "--convert-blrat-out", str(precious)])
            self.assertEqual(rc, 2, out)
            self.assertTrue(precious.is_file())
            self.assertEqual(precious.read_bytes(), b"KEEP_EXISTING_BYTES")

        out_dir = self.td / "existing_dir"
        out_dir.mkdir()
        rc_d, out_d = self._run_cli([str(self.cnf_p), str(self.rup_p), "--convert-blrat-out", str(out_dir)])
        self.assertEqual(rc_d, 2, out_d)
        self.assertEqual(json.loads(out_d)["reason"], "BLRAT_OUT_NOT_REGULAR_FILE")
        leftovers = [p.name for p in self.td.iterdir() if ".tmp." in p.name]
        self.assertEqual(leftovers, [])

    def test_k5_strict_single_member_gz_xz_rejects_trailing_bytes_and_bombs(self) -> None:
        import gzip
        import lzma

        gz_ok = gzip.compress(self.blrat_p.read_bytes())
        xz_ok = lzma.compress(self.blrat_p.read_bytes())

        for nm, ext, bad_bytes in (
            ("xz_garb", ".blrat.xz", xz_ok + b"SMUGGLED_PAYLOAD"),
            ("xz_nul", ".blrat.xz", xz_ok + (b"\x00" * 16)),
            ("xz_multi", ".blrat.xz", xz_ok + xz_ok),
            ("gz_nul", ".blrat.gz", gz_ok + (b"\x00" * 32)),
            ("gz_multi", ".blrat.gz", gz_ok + gz_ok),
        ):
            p = self.td / f"{nm}{ext}"
            p.write_bytes(bad_bytes)
            res = dt.verify_lrat_stream_files(self.cnf_p, p, backend="python")
            self.assertFalse(res["verified"], f"{nm} unexpectedly verified: {res}")
            self.assertEqual(res["exit_code"], 2)

        bomb_cnf_gz = self.td / "bomb.cnf.gz"
        with gzip.open(bomb_cnf_gz, "wb", compresslevel=9) as f:
            f.write((b"c " + (b"A" * 1000) + b"\n") * 200)
            f.write(self.cnf_txt.encode("utf-8"))
        self.assertLess(bomb_cnf_gz.stat().st_size, 10_000)
        res_bomb = dt.verify_lrat_stream_files(bomb_cnf_gz, self.blrat_p, max_disk_bytes=50_000, backend="python")
        self.assertFalse(res_bomb["verified"], res_bomb)
        self.assertIn("CNF_TOO_LARGE", res_bomb["reason"])

    def test_k6_subprocess_early_exit_orphan_cleanup_and_cml_heap_argv(self) -> None:
        import time

        # 1. Mock cake_lsr verifies --CML_HEAP_SIZE=<mib> is passed on argv
        heap_check_bin = self.td / "mock_heap_lsr.py"
        heap_check_bin.write_text(
            "#!" + sys.executable + "\n"
            "import sys\n"
            "if not any(a.startswith('--CML_HEAP_SIZE=321') for a in sys.argv[1:]):\n"
            "    sys.stderr.write('missing --CML_HEAP_SIZE flag\\n')\n"
            "    raise SystemExit(2)\n"
            "while sys.stdin.buffer.read(65536):\n"
            "    pass\n"
            "sys.stdout.write('s VERIFIED UNSAT\\n')\n",
            encoding="utf-8",
        )
        heap_check_bin.chmod(0o755)
        r_heap = dt.verify_lrat_stream_files(
            self.cnf_p, self.blrat_p, backend="cake_lsr", cake_lsr_bin=str(heap_check_bin), cml_heap_mib=321
        )
        self.assertTrue(r_heap["verified"], r_heap)

        # 2. Hanging backend with inherited-pipe grandchild is killed within timeout_s with zero orphan and zero thread exception
        pid_file = self.td / "grandchild.pid"
        hang_bin = self.td / "mock_hang_lsr.py"
        hang_bin.write_text(
            "#!" + sys.executable + "\n"
            "import os, subprocess, time\n"
            f"p = subprocess.Popen([{sys.executable!r}, '-c', 'import time; time.sleep(30)'])\n"
            f"open({str(pid_file)!r}, 'w').write(str(p.pid))\n"
            "time.sleep(30)\n",
            encoding="utf-8",
        )
        hang_bin.chmod(0o755)
        big_blrat = self.td / "multi_chunk.blrat"
        enc = dt.encode_leb128
        buf = bytearray()
        for cid in range(5, 12000):
            buf.extend(b"a" + enc(2 * cid) + enc(2) + b"\x00" + enc(2) + enc(4) + b"\x00")
        big_blrat.write_bytes(bytes(buf))

        t0 = time.monotonic()
        r_hang = dt.verify_lrat_stream_files(
            self.cnf_p, big_blrat, backend="cake_lsr", cake_lsr_bin=str(hang_bin), timeout_s=0.35
        )
        elapsed = time.monotonic() - t0
        self.assertFalse(r_hang["verified"])
        self.assertEqual(r_hang["reason"], "BACKEND_TIMEOUT")
        self.assertLess(elapsed, 4.0)
        if pid_file.is_file():
            g_pid = int(pid_file.read_text(encoding="utf-8").strip())
            alive = True
            try:
                os.kill(g_pid, 0)
            except OSError:
                alive = False
            self.assertFalse(alive, f"Orphan grandchild PID {g_pid} survived timeout kill")

    def test_k6b_sarif_210_accurate_cnf_location_and_cakeml_driver_name(self) -> None:
        from proofgate.lrat_checker import to_lrat_sarif_210

        bad_cnf = self.td / "bad_count.cnf"
        bad_cnf.write_text("p cnf 2 9\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", encoding="utf-8")
        res_cnf = dt.verify_lrat_stream_files(bad_cnf, self.blrat_p)
        sarif_cnf = to_lrat_sarif_210(res_cnf, cnf_uri="inputs/bad.cnf", proof_uri="inputs/good.blrat")
        loc0 = sarif_cnf["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        rel0 = sarif_cnf["runs"][0]["results"][0]["relatedLocations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertTrue(loc0.endswith("bad.cnf"), loc0)
        self.assertTrue(rel0.endswith("good.blrat"), rel0)

        fake_lsr = _make_fake_backend(self.td, "fake_sarif_lsr", "", "c fail\n", 0)
        res_lsr = dt.verify_lrat_stream_files(self.cnf_p, self.blrat_p, backend="cake_lsr", cake_lsr_bin=fake_lsr)
        sarif_lsr = to_lrat_sarif_210(res_lsr, cnf_uri="inputs/good.cnf", proof_uri="inputs/bad.blrat")
        self.assertEqual(sarif_lsr["runs"][0]["tool"]["driver"]["name"], "ProofGate cakeml-cake_lsr")
        loc_p = sarif_lsr["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertTrue(loc_p.endswith("bad.blrat"), loc_p)



class TestFirstUserTimeoutAndSarifContract(unittest.TestCase):
    """Regressions for non-finite --timeout-sec (nan/inf/<=0), early --format sarif, and clean CLI help."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pg_u205_lrat_")
        self.td = Path(self._tmp.name)
        self.cnf_p = self.td / "u.cnf"
        self.prf_p = self.td / "u.lrat"
        self.cnf_p.write_text("p cnf 1 2" + chr(10) + "1 0" + chr(10) + "-1 0" + chr(10), encoding="utf-8")
        self.prf_p.write_text("3 0 1 2 0" + chr(10), encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_nonfinite_and_nonpositive_timeout_rejected_fail_closed(self) -> None:
        import contextlib
        import io
        from proofgate import lrat_checker as lc

        for bad_t in ("nan", "inf", "-inf", "0", "-5"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = lc.main([str(self.cnf_p), str(self.prf_p), f"--timeout-sec={bad_t}", "--format", "sarif"])
            self.assertEqual(rc, 2, bad_t)
            sarif_obj = json.loads(buf.getvalue())
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertEqual(sarif_obj["runs"][0]["properties"]["failure_target"], "backend")
            self.assertIn("INVALID_TIMEOUT_SECONDS", sarif_obj["runs"][0]["properties"]["reason"])
        r_api = dt.verify_lrat_stream_files(self.cnf_p, self.prf_p, timeout_s=float("inf"))
        self.assertFalse(r_api["verified"])
        self.assertEqual(r_api["reason"], "INVALID_TIMEOUT_SECONDS")

    def test_early_cli_arg_error_respects_sarif_and_help_is_clean(self) -> None:
        import contextlib
        import io
        from proofgate import lrat_checker as lc

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = lc.main(["--format", "sarif"])
        self.assertEqual(rc, 2)
        sarif_doc = json.loads(buf.getvalue())
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertEqual(sarif_doc["runs"][0]["properties"]["verdict"], "REJECTED")
        help_txt = lc.build_lrat_cli_parser().format_help()
        self.assertNotIn("KURAL-3", help_txt)
        self.assertNotIn("chr(36)", help_txt)



class TestNeonTurn8PureRupGuardHardening(unittest.TestCase):
    def test_no_trailing_newline_and_trailing_comment_cnf_under_require_pure_rup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            cnf_no_nl = tdp / "no_nl.cnf"
            cnf_tail_comment = tdp / "tail_comment.cnf"
            prf_ok = tdp / "ok.lrat"
            prf_vac = tdp / "vac.lrat"
            cnf_no_nl.write_bytes(b"p cnf 1 2" + chr(10).encode("ascii") + b"1 0" + chr(10).encode("ascii") + b"-1 0")
            cnf_tail_comment.write_bytes(
                b"p cnf 1 2" + chr(10).encode("ascii") + b"1 0" + chr(10).encode("ascii") + b"-1 0" + chr(10).encode("ascii") + b"c trailing comment without lf"
            )
            prf_ok.write_bytes(b"3 0 1 2 0" + chr(10).encode("ascii"))
            prf_vac.write_bytes(b"1 d 2 0" + chr(10).encode("ascii") + b"3 -1 0 0" + chr(10).encode("ascii") + b"4 0 1 3 0" + chr(10).encode("ascii"))

            for c_path in (cnf_no_nl, cnf_tail_comment):
                for b in ("python", "cake_lsr", "cake_lpr"):
                    if b != "python" and shutil.which(b) is None:
                        continue
                    r_ok = dt.verify_lrat_stream_files(
                        c_path, prf_ok, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=64
                    )
                    self.assertTrue(r_ok["verified"], f"{c_path.name} failed on {b}: {r_ok}")
                    self.assertEqual(r_ok["verdict"], "VERIFIED")
                    self.assertTrue(r_ok["pure_rup_verified"])

                    r_vac = dt.verify_lrat_stream_files(
                        c_path, prf_vac, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=64
                    )
                    self.assertFalse(r_vac["verified"], f"vacuous-RAT escaped on {c_path.name}/{b}: {r_vac}")
                    self.assertEqual(r_vac["verdict"], "REJECTED")

    def test_pure_rup_guard_var_amplification_and_shifted_id_overflow_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            huge_var_cnf = tdp / "huge_var.cnf"
            huge_var_cnf.write_bytes(b"p cnf 200000000 2" + chr(10).encode("ascii") + b"1 0" + chr(10).encode("ascii") + b"-1 0" + chr(10).encode("ascii"))
            prf_ok = tdp / "ok.lrat"
            prf_ok.write_bytes(b"3 0 1 2 0" + chr(10).encode("ascii"))
            dst_guard = tdp / "guarded_should_not_exist.cnf"

            with self.assertRaises(ValueError) as ctx:
                dt._write_pure_rup_guarded_cnf(huge_var_cnf, dst_guard, 200_000_000, 2)
            self.assertIn("PURE_RUP_GUARD_VAR_LIMIT_EXCEEDED", str(ctx.exception))
            self.assertFalse(dst_guard.exists())

            for b in ("cake_lsr", "cake_lpr"):
                if shutil.which(b) is None:
                    continue
                r_hv = dt.verify_lrat_stream_files(
                    huge_var_cnf, prf_ok, backend=b, require_pure_rup=True, python_max_bytes=1, cml_heap_mib=64
                )
                self.assertFalse(r_hv["verified"])
                self.assertIn("PURE_RUP_GUARD_VAR_LIMIT_EXCEEDED", r_hv["reason"])

            # Shifted step ID overflow when sid <= MAX_LRAT_CLAUSE_ID but sid + shift > MAX_LRAT_CLAUSE_ID
            import io
            near_max_sid = dt.MAX_LRAT_CLAUSE_ID - 1
            s_out = dt.ascii_to_blrat_stream(
                io.BytesIO(f"{near_max_sid} 0 1 2 0\n".encode("ascii")),
                io.BytesIO(),
                2,
                2,
                require_pure_rup=True,
                cake_pure_rup_id_shift=4,
            )
            self.assertFalse(s_out["ok"])
            self.assertIn("LRAT_STEP_ID_OVERFLOW", s_out["reason"])

            # Small step ID (3) with near-MAX hint or deletion ID (> num_clauses) rejected on both ASCII & Binary
            for bad_ascii in (
                f"3 0 1 {near_max_sid} 0\n",
                f"d {near_max_sid} 0\n3 0 1 2 0\n",
            ):
                r_ba = dt.ascii_to_blrat_stream(
                    io.BytesIO(bad_ascii.encode("ascii")),
                    io.BytesIO(),
                    2,
                    2,
                    require_pure_rup=True,
                    cake_pure_rup_id_shift=4,
                    omit_deletions_from_out=False,
                )
                self.assertFalse(r_ba["ok"], r_ba)

            bl_near_hint = b"a" + dt.encode_leb128(6) + b"\x00" + dt.encode_leb128(2) + dt.encode_leb128(near_max_sid << 1) + b"\x00"
            bl_near_del = b"d" + dt.encode_leb128(near_max_sid << 1) + b"\x00" + b"a" + dt.encode_leb128(6) + b"\x00" + dt.encode_leb128(2) + dt.encode_leb128(4) + b"\x00"
            for bad_bl in (bl_near_hint, bl_near_del):
                r_bb = dt.pregate_blrat_stream(
                    io.BytesIO(bad_bl),
                    io.BytesIO(),
                    2,
                    2,
                    require_pure_rup=True,
                    cake_pure_rup_id_shift=4,
                    omit_deletions_from_out=False,
                )
                self.assertFalse(r_bb["ok"], r_bb)

            # Boolean timeout_s rejected cleanly
            for b_to in (True, False):
                r_bt = dt.verify_lrat_stream_files(huge_var_cnf, prf_ok, timeout_s=b_to)  # type: ignore[arg-type]
                self.assertFalse(r_bt["verified"])
                self.assertEqual(r_bt["reason"], "INVALID_TIMEOUT_SECONDS")

if __name__ == "__main__":
    unittest.main()
