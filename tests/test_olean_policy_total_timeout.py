# SPDX-License-Identifier: MIT
"""Regression tests for shared monotonic wall-clock deadline in check-olean-policy."""

from __future__ import annotations

import ctypes
import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest

from proofgate.strict_olean_policy import audit_and_seal_olean_project


def _make_exec(path: pathlib.Path, content: str) -> pathlib.Path:
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IEXEC)
    return path


def _write_fake_lean(td: pathlib.Path, modules: list[str], *, sleep_sec: float = 0.0, sleep_stage: str = "") -> pathlib.Path:
    mod_lines = "\n".join(f'    print("PG_POLICY_AUDITED_MOD|{m}")' for m in modules)
    src = (
        "#!/usr/bin/env python3\n"
        "import sys, time\n"
        f"sleep_sec = {sleep_sec!r}\n"
        f"sleep_stage = {sleep_stage!r}\n"
        "args = sys.argv[1:]\n"
        "if sleep_sec > 0:\n"
        "    if sleep_stage == 'lib_compile' and 'PgStrictAuditLibV2.lean' in ' '.join(args):\n"
        "        time.sleep(sleep_sec)\n"
        "    elif sleep_stage == 'module_compile' and '-o' in args and 'PgStrictAuditLibV2.lean' not in ' '.join(args):\n"
        "        time.sleep(sleep_sec)\n"
        "    elif sleep_stage == 'policy_audit' and '-o' not in args:\n"
        "        time.sleep(sleep_sec)\n"
        "if '-o' not in args:\n"
        "    import pathlib as _pl, re as _re\n"
        "    _nonce = ''\n"
        "    for _a in args:\n"
        "        if _a.endswith('PgRunner.lean') and _pl.Path(_a).is_file():\n"
        "            _toks = _pl.Path(_a).read_text(encoding='utf-8').strip().split()\n"
        "            if _toks and _toks[-1].startswith(chr(34)) and _toks[-1].endswith(chr(34)):\n"
        "                _nonce = _toks[-1].strip(chr(34))\n"
        "    if _nonce: print('PG_POLICY_NONCE_START|' + _nonce)\n"
        + mod_lines
        + "\n"
        f"    print('PG_POLICY_OK|{len(modules)}|' + _nonce if _nonce else 'PG_POLICY_OK|{len(modules)}')\n"
        "    if _nonce: print('PG_POLICY_NONCE_END|' + _nonce)\n"
        "sys.exit(0)\n"
    )
    return _make_exec(td / f"fake_lean_{sleep_stage or 'ok'}.py", src)


class TestOleanPolicyTotalTimeout(unittest.TestCase):
    def test_stuck_first_module_stops_immediately_and_skips_rest(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_first_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            for m in ("ModA", "ModB", "ModC"):
                (proj / f"{m}.olean").write_bytes(b"fake")
            seen_log = td / "seen.log"
            fake_lean = _write_fake_lean(td, ["ModA", "ModB", "ModC"])
            fake_lc = _make_exec(
                td / "fake_lc.py",
                "#!/usr/bin/env python3\n"
                "import pathlib, sys, time\n"
                "mod = sys.argv[-1]\n"
                f"with pathlib.Path({str(seen_log)!r}).open('a', encoding='utf-8') as f:\n"
                "    f.write(mod + '\\n')\n"
                "time.sleep(5.0)\n",
            )
            t0 = time.monotonic()
            res = audit_and_seal_olean_project(
                proj,
                "ModA",
                compile_sources=False,
                seal_olean=True,
                lean_bin=str(fake_lean),
                leanchecker_bin=str(fake_lc),
                verify_kernel_replay=True,
                timeout_sec=5.0,
                total_timeout_sec=0.45,
            )
            elapsed = time.monotonic() - t0
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertEqual(res["interrupted_module"], "ModA")
            self.assertEqual(res["interrupted_stage"], "leanchecker_replay")
            self.assertEqual(res["total_timeout_sec"], 0.45)
            self.assertEqual(res["kernel_replay_modules"], [])
            self.assertLess(elapsed, 1.5)
            seen = seen_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(seen, ["ModA"])

    def test_stuck_middle_module_records_completed_and_skips_remaining(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_mid_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            for m in ("ModA", "ModB", "ModC"):
                (proj / f"{m}.olean").write_bytes(b"fake")
            seen_log = td / "seen.log"
            fake_lean = _write_fake_lean(td, ["ModA", "ModB", "ModC"])
            fake_lc = _make_exec(
                td / "fake_lc.py",
                "#!/usr/bin/env python3\n"
                "import pathlib, sys, time\n"
                "mod = sys.argv[-1]\n"
                f"with pathlib.Path({str(seen_log)!r}).open('a', encoding='utf-8') as f:\n"
                "    f.write(mod + '\\n')\n"
                "if mod == 'ModB':\n"
                "    time.sleep(5.0)\n"
                "time.sleep(0.05)\n",
            )
            res = audit_and_seal_olean_project(
                proj,
                "ModA",
                compile_sources=False,
                seal_olean=False,
                lean_bin=str(fake_lean),
                leanchecker_bin=str(fake_lc),
                verify_kernel_replay=True,
                timeout_sec=5.0,
                total_timeout_sec=0.5,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertEqual(res["interrupted_module"], "ModB")
            self.assertEqual(res["kernel_replay_modules"], ["ModA"])
            self.assertFalse(res["sealed"])
            seen = seen_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(seen, ["ModA", "ModB"])

    def test_two_slow_modules_share_deadline_no_nxtimeout_growth(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_pair_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            (proj / "ModA.olean").write_bytes(b"fake")
            (proj / "ModB.olean").write_bytes(b"fake")
            fake_lean = _write_fake_lean(td, ["ModA", "ModB"])
            fake_lc = _make_exec(
                td / "fake_lc.py",
                "#!/usr/bin/env python3\nimport time\ntime.sleep(0.4)\n",
            )
            t0 = time.monotonic()
            res = audit_and_seal_olean_project(
                proj,
                "ModB",
                compile_sources=False,
                seal_olean=False,
                lean_bin=str(fake_lean),
                leanchecker_bin=str(fake_lc),
                verify_kernel_replay=True,
                timeout_sec=2.0,
                total_timeout_sec=0.55,
            )
            elapsed = time.monotonic() - t0
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertIn(res["interrupted_module"], ("ModA", "ModB"))
            self.assertLess(elapsed, 1.3)

    @unittest.skipIf(os.name == "nt", "POSIX process group kill test")
    def test_grandchild_process_is_terminated_on_deadline(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_leak_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            (proj / "ModA.olean").write_bytes(b"fake")
            pid_file = td / "grandchild.pid"
            fake_lean = _write_fake_lean(td, ["ModA"])
            fake_lc = _make_exec(
                td / "fake_lc_spawn.py",
                "#!/usr/bin/env python3\n"
                "import pathlib, subprocess, sys, time\n"
                "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
                f"pathlib.Path({str(pid_file)!r}).write_text(str(child.pid), encoding='utf-8')\n"
                "time.sleep(30)\n",
            )
            res = audit_and_seal_olean_project(
                proj,
                "ModA",
                compile_sources=False,
                seal_olean=False,
                lean_bin=str(fake_lean),
                leanchecker_bin=str(fake_lc),
                verify_kernel_replay=True,
                timeout_sec=5.0,
                total_timeout_sec=0.5,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertTrue(pid_file.is_file())
            gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
            # Give the OS a brief moment to reap the killed process group
            alive = True
            for _ in range(10):
                try:
                    os.kill(gc_pid, 0)
                except ProcessLookupError:
                    alive = False
                    break
                time.sleep(0.05)
            self.assertFalse(alive, f"Grandchild process {gc_pid} leaked after deadline")

    def test_invalid_timeout_budgets_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_bad_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            (proj / "ModA.olean").write_bytes(b"fake")
            for bad in (0, -1, float("nan"), float("inf"), True):
                res = audit_and_seal_olean_project(
                    proj,
                    "ModA",
                    compile_sources=False,
                    seal_olean=False,
                    total_timeout_sec=bad,  # type: ignore[arg-type]
                )
                self.assertEqual(res["verdict"], "REJECT", msg=repr(bad))
                self.assertEqual(res["primary_code"], "REJECT_INVALID_TIMEOUT_BUDGET", msg=repr(bad))
                self.assertFalse(res["sealed"])

    def test_parallel_invocations_do_not_contaminate_deadlines(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_par_") as td_str:
            td = pathlib.Path(td_str)
            p_fast = td / "fast"
            p_slow = td / "slow"
            p_fast.mkdir()
            p_slow.mkdir()
            (p_fast / "FastMod.olean").write_bytes(b"fake")
            (p_slow / "SlowMod.olean").write_bytes(b"fake")
            lean_fast = _write_fake_lean(td / "lf" if False else td, ["FastMod"])
            lc_fast = _make_exec(td / "lc_fast.py", "#!/usr/bin/env python3\nimport time\ntime.sleep(0.05)\n")
            lc_slow = _make_exec(td / "lc_slow.py", "#!/usr/bin/env python3\nimport time\ntime.sleep(5.0)\n")

            results: dict[str, dict] = {}

            def _run(name: str, proj: pathlib.Path, mod: str, lc: pathlib.Path, budget: float) -> None:
                results[name] = audit_and_seal_olean_project(
                    proj,
                    mod,
                    compile_sources=False,
                    seal_olean=False,
                    lean_bin=str(lean_fast),
                    leanchecker_bin=str(lc),
                    verify_kernel_replay=True,
                    timeout_sec=5.0,
                    total_timeout_sec=budget,
                )

            t1 = threading.Thread(target=_run, args=("fast", p_fast, "FastMod", lc_fast, 2.0))
            t2 = threading.Thread(target=_run, args=("slow", p_slow, "SlowMod", lc_slow, 0.4))
            t1.start()
            t2.start()
            t1.join(timeout=5.0)
            t2.join(timeout=5.0)
            self.assertEqual(results["fast"]["verdict"], "ACCEPT")
            self.assertEqual(results["slow"]["verdict"], "REJECT")
            self.assertEqual(results["slow"]["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertEqual(results["slow"]["interrupted_module"], "SlowMod")

    def test_compile_and_policy_audit_stages_fail_closed_on_deadline(self) -> None:
        for stage in ("lib_compile", "module_compile", "policy_audit"):
            with self.subTest(stage=stage):
                with tempfile.TemporaryDirectory(prefix=f"pg_to_{stage}_") as td_str:
                    td = pathlib.Path(td_str)
                    proj = td / "proj"
                    proj.mkdir()
                    (proj / "ModA.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
                    fake_lean = _write_fake_lean(td, ["ModA"], sleep_sec=5.0, sleep_stage=stage)
                    res = audit_and_seal_olean_project(
                        proj,
                        "ModA",
                        compile_sources=True,
                        seal_olean=False,
                        lean_bin=str(fake_lean),
                        verify_kernel_replay=False,
                        timeout_sec=5.0,
                        total_timeout_sec=0.35,
                    )
                    self.assertEqual(res["verdict"], "REJECT")
                    self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
                    self.assertEqual(res["interrupted_stage"], stage)
                    self.assertFalse(res["sealed"])

    def test_cli_total_timeout_flag_returns_machine_readable_json(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_cli_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            target = proj / "ModA.olean"
            target.write_bytes(b"fake")
            res = subprocess.run(
                [
                    sys.executable,
                    "-O",
                    "-B",
                    "-m",
                    "proofgate.cli",
                    "check-olean-policy",
                    str(target),
                    "--no-compile",
                    "--total-timeout-sec",
                    "0",
                    "--format",
                    "json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 1)
            out = json.loads(res.stdout)
            self.assertEqual(out["verdict"], "REJECT")
            self.assertEqual(out["primary_code"], "REJECT_INVALID_TIMEOUT_BUDGET")
            self.assertFalse(out["sealed"])

    def test_invalid_timeout_strict_json_and_overflow_int(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_to_nan_") as td_str:
            proj = pathlib.Path(td_str)
            (proj / "ModA.olean").write_bytes(b"fake")
            for bad_val in (float("nan"), float("inf"), float("-inf"), 10**400):
                with self.subTest(bad_val=repr(bad_val)):
                    res = audit_and_seal_olean_project(
                        proj,
                        "ModA",
                        compile_sources=False,
                        seal_olean=False,
                        verify_kernel_replay=False,
                        total_timeout_sec=bad_val,
                    )
                    self.assertEqual(res["verdict"], "REJECT")
                    self.assertEqual(res["primary_code"], "REJECT_INVALID_TIMEOUT_BUDGET")
                    self.assertFalse(res["sealed"])
                    encoded = json.dumps(res, allow_nan=False)
                    parsed = json.loads(encoded)
                    self.assertEqual(parsed["primary_code"], "REJECT_INVALID_TIMEOUT_BUDGET")

    def test_deadline_expired_during_merkle_seal_rejects_unsealed(self) -> None:
        from unittest import mock
        import proofgate.rfc6962_olean_merkle as merkle_mod
        import proofgate.strict_olean_policy as sop

        with tempfile.TemporaryDirectory(prefix="pg_to_seal_") as td_str:
            td = pathlib.Path(td_str)
            proj = td / "proj"
            proj.mkdir()
            (proj / "ModA.olean").write_bytes(b"fake-a")
            fake_lean = _write_fake_lean(td, ["ModA"], sleep_sec=0.0)
            real_hash = merkle_mod.hash_olean_file

            def slow_hash(*args, **kwargs):
                time.sleep(0.35)
                return real_hash(*args, **kwargs)

            with mock.patch.object(merkle_mod, "hash_olean_file", side_effect=slow_hash):
                res = sop.audit_and_seal_olean_project(
                    proj,
                    "ModA",
                    compile_sources=False,
                    seal_olean=True,
                    lean_bin=str(fake_lean),
                    verify_kernel_replay=False,
                    timeout_sec=5.0,
                    total_timeout_sec=0.25,
                )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
            self.assertEqual(res["interrupted_stage"], "merkle_seal")
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertEqual(res["olean_artifacts"], [])

    def test_terminate_process_group_closes_pipes_and_skips_killpg_when_exited(self) -> None:
        from unittest import mock
        import proofgate.strict_olean_policy as sop

        fake_proc = mock.MagicMock()
        fake_proc.returncode = 0
        fake_proc.pid = 99999
        fake_proc.stdin = mock.MagicMock()
        fake_proc.stdout = mock.MagicMock()
        fake_proc.stderr = mock.MagicMock()
        with mock.patch.object(sop.os, "killpg") as m_killpg:
            sop._terminate_process_group(fake_proc)
        m_killpg.assert_not_called()
        fake_proc.stdin.close.assert_called_once()
        fake_proc.stdout.close.assert_called_once()
        fake_proc.stderr.close.assert_called_once()

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux PR_SET_CHILD_SUBREAPER negative regression")
    def test_negative_regression_unreaped_grandchild_is_zombie_until_pgid_reap_and_sibling_preserved(
        self,
    ) -> None:
        from unittest import mock
        import proofgate.strict_olean_policy as sop

        libc = sop._get_linux_libc()
        self.assertIsNotNone(libc)

        with tempfile.TemporaryDirectory(prefix="pg_to_f4neg_") as td_str:
            td = pathlib.Path(td_str)
            pid_pair = td / "pids.txt"
            spawner = _make_exec(
                td / "spawn_gc.py",
                "#!/usr/bin/env python3\n"
                "import os, pathlib, subprocess, sys, time\n"
                "gc = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
                f"pathlib.Path({str(pid_pair)!r}).write_text(f'{{os.getpid()}},{{gc.pid}}', encoding='utf-8')\n"
                "time.sleep(30)\n",
            )
            sibling = subprocess.Popen(
                [sys.executable, "-c", "import time; time.sleep(0.35)"],
                start_new_session=True,
            )
            acquired = sop._acquire_subreaper()
            self.assertTrue(acquired)
            captured_pgid = 0
            gc_pid = 0
            try:
                with mock.patch.object(sop, "_reap_process_group_descendants", return_value=None):
                    proc_res, timed_out = sop._run_subprocess_with_deadline(
                        [str(spawner)],
                        env=dict(os.environ),
                        per_call_timeout_sec=0.25,
                        deadline=time.monotonic() + 0.25,
                    )
                self.assertIsNone(proc_res)
                self.assertTrue(timed_out)
                self.assertTrue(pid_pair.is_file())
                p_str, gc_str = pid_pair.read_text(encoding="utf-8").strip().split(",")
                captured_pgid = int(p_str)
                gc_pid = int(gc_str)

                # Negative control: without _reap_process_group_descendants, the killed reparented
                # grandchild remains in the process table as a zombie (`os.kill(gc_pid, 0)` succeeds).
                time.sleep(0.05)
                zombie_present = False
                try:
                    os.kill(gc_pid, 0)
                    zombie_present = True
                except ProcessLookupError:
                    zombie_present = False
                self.assertTrue(
                    zombie_present,
                    f"Negative control failed: expected unreaped zombie for grandchild {gc_pid}",
                )

                # Scoped pgid reaping reaps `gc_pid` while leaving unrelated `sibling` untouched.
                sop._reap_process_group_descendants(captured_pgid, budget_sec=1.0)
                with self.assertRaises(ProcessLookupError):
                    os.kill(gc_pid, 0)
            finally:
                sop._release_subreaper()
                sib_rc = sibling.wait(timeout=5.0)
                self.assertEqual(sib_rc, 0)

        self.assertEqual(sop._SUBREAPER_REFCOUNT, 0)
        cur_state = ctypes.c_int(-1)
        rc_get = int(libc.prctl(sop._PR_GET_CHILD_SUBREAPER, ctypes.byref(cur_state), 0, 0, 0))
        self.assertEqual(rc_get, 0)
        self.assertEqual(int(cur_state.value), sop._SUBREAPER_PREV_STATE)


if __name__ == "__main__":
    unittest.main()
