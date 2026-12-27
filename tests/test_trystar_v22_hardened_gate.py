# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest, CPython 3.11+ differential, PBT, and Lean 4.36.0 replay suite
for PG-OCEMI-TRYSTAR-CTX-01 v2.2.0 (closing BLG-3CF73DA7 D8..D12 and SG-1..SG-11).

Python 3.10 parse-safe (PEP 654 `except*` snippets are parsed/compiled dynamically on Python 3.11+).
"""
from __future__ import annotations

import ast
import asyncio
import contextvars
import operator
import os
import pathlib
import random
import shutil
import subprocess
import sys
import unittest

from proofgate import check_python_source, export_sarif, findings_from_gate_result
from proofgate.ast_v3_hardened_gate import check_python_source_v3
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.trystar_contextvar_gate import TRYSTAR_V2_VERSION, audit_python_trystar_v2

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


def _build_cpython_trystar_probe_source(body_code: str, setup_code: str = "") -> str:
    return (
        "ROLE = contextvars.ContextVar('ROLE', default='guest')\n"
        "OTHER = contextvars.ContextVar('OTHER', default='other')\n"
        "tk0 = ROLE.set('guest')\n"
        "seen = 'guest'\n"
        + (setup_code + "\n" if setup_code else "")
        + "try:\n"
        + "\n".join("    " + ln for ln in body_code.splitlines())
        + "\nexcept BaseException:\n"
        + "    pass\n"
        + "finally:\n"
        + "    ROLE.reset(tk0)\n"
    )


def _run_cpython_trystar_probe(body_code: str, setup_code: str = "") -> str:
    ns = {"contextvars": contextvars, "operator": operator}
    program = _build_cpython_trystar_probe_source(body_code, setup_code)
    exec(compile(program, "<trystar_v22_probe>", "exec", optimize=0), ns)
    return str(ns["seen"])


class TestTryStarV22FormalAndHygiene(unittest.TestCase):
    def test_version_and_formal_lean_static_audit(self) -> None:
        self.assertEqual(TRYSTAR_V2_VERSION, "2.2.0")
        lean_path = REPO_ROOT / "formal" / "ProofGateTryStarContextVarV22Soundness.lean"
        self.assertTrue(lean_path.is_file())
        lean_src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)

        res = check_lean_source_v3(
            lean_src,
            strict=True,
            check_g30_junk_guards=True,
            check_g30_polarity_junk=True,
            require_all_print_axioms=True,
        )
        self.assertEqual(res.verdict, "ACCEPT", res.violations)
        self.assertEqual(res.theorem_count, 18)
        self.assertEqual(res.printed_theorem_count, 18)
        self.assertTrue(res.has_auto_implicit_false)

    def test_formal_trystar_v2_and_v22_lean_kernel_replay(self) -> None:
        lean_bin = _find_lean_binary()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        if lean_bin is None:
            if require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
            self.skipTest("lean binary not installed in this environment")

        for rel in (
            "formal/ProofGateTryStarContextVarV2Soundness.lean",
            "formal/ProofGateTryStarContextVarV22Soundness.lean",
        ):
            fpath = REPO_ROOT / rel
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(fpath)],
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"{rel} failed lean --trust=0 -DwarningAsError=true:\n{proc.stdout}\n{proc.stderr}",
            )
            self.assertNotIn("sorryAx", proc.stdout + proc.stderr)


@unittest.skipUnless(hasattr(ast, "TryStar"), "PEP 654 ast.TryStar requires Python 3.11+")
class TestTryStarV22HardenedGate(unittest.TestCase):
    def _assert_leak_and_rejected(self, body_code: str, setup_code: str = "") -> None:
        full_src = (setup_code + "\n" + body_code).strip() + "\n"
        rt_seen = _run_cpython_trystar_probe(body_code, setup_code)
        self.assertEqual(rt_seen, "admin", f"Expected CPython runtime leak 'admin', got {rt_seen!r} for:\n{full_src}")

        res_v22 = audit_python_trystar_v2(full_src)
        self.assertEqual(res_v22["verdict"], "REJECT", f"Expected v2.2.0 REJECT on:\n{full_src}")
        self.assertGreaterEqual(res_v22["violation_count"], 1)

        res_ast = check_python_source(full_src)
        self.assertEqual(res_ast.verdict, "REJECT", full_src)
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res_ast.violations)

        res_ast_v3 = check_python_source_v3(full_src)
        self.assertEqual(res_ast_v3.verdict, "REJECT", full_src)
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res_ast_v3.violations)

    def test_blg_3cf73da7_seven_bypasses_d8_d9_d10_d12_closed(self) -> None:
        vectors = [
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = ROLE.set('admin')\n"
                "    try:\n"
                "        pass\n"
                "    finally:\n"
                "        assert False\n"
                "        ROLE.reset(tok)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = ROLE.set('admin')\n"
                "    try:\n"
                "        pass\n"
                "    finally:\n"
                "        _ = [][0]\n"
                "        ROLE.reset(tok)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = ROLE.set('admin')\n"
                "    try:\n"
                "        import math as tok\n"
                "    finally:\n"
                "        ROLE.reset(tok)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    setter = ROLE.set\n"
                "    setter('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    getattr(ROLE, 'set')('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "box = [ROLE]",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = box[0].set('admin')\n"
                "    try:\n"
                "        box[0] = OTHER\n"
                "    finally:\n"
                "        box[0].reset(tok)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "class H: pass\nh = H()\nh.var = ROLE",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = h.var.set('admin')\n"
                "    try:\n"
                "        h.var = OTHER\n"
                "    finally:\n"
                "        h.var.reset(tok)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
        ]
        for setup_code, body_code in vectors:
            with self.subTest(body=body_code[:60]):
                self._assert_leak_and_rejected(body_code, setup_code)

    def test_negative_regression_optimize_1_strips_finally_assert_while_probe_preserves_leak_under_dash_o(
        self,
    ) -> None:
        d10_body = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    tok = ROLE.set('admin')\n"
            "    try:\n"
            "        pass\n"
            "    finally:\n"
            "        assert False\n"
            "        ROLE.reset(tok)\n"
            "except* KeyError:\n"
            "    seen = ROLE.get()\n"
        )
        program = _build_cpython_trystar_probe_source(d10_body)
        ns_opt1 = {"contextvars": contextvars, "operator": operator}
        exec(compile(program, "<trystar_v22_probe_opt1>", "exec", optimize=1), ns_opt1)
        self.assertEqual(
            ns_opt1["seen"],
            "guest",
            "Negative control failed: optimize=1 must strip `assert False` so ROLE.reset(tok) executes",
        )
        self.assertEqual(_run_cpython_trystar_probe(d10_body), "admin")

        env = dict(os.environ)
        existing_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{REPO_ROOT}{os.pathsep}{existing_pp}" if existing_pp else str(REPO_ROOT)
        sub = subprocess.run(
            [
                sys.executable,
                "-O",
                "-W",
                "error",
                "-c",
                (
                    "import sys\n"
                    "from tests.test_trystar_v22_hardened_gate import _run_cpython_trystar_probe\n"
                    "from proofgate.trystar_contextvar_gate import audit_python_trystar_v2\n"
                    f"body = {d10_body!r}\n"
                    "if sys.flags.optimize < 1:\n"
                    "    raise SystemExit('expected -O optimize>=1')\n"
                    "seen = _run_cpython_trystar_probe(body)\n"
                    "verdict = audit_python_trystar_v2(body)['verdict']\n"
                    "print(f'{seen}|{verdict}')\n"
                ),
            ],
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        self.assertEqual(sub.returncode, 0, f"Subprocess -O probe failed: {sub.stderr}")
        self.assertEqual(sub.stdout.strip(), "admin|REJECT")

    def test_sg1_to_sg8_and_sg10_sg11_counterexamples_closed(self) -> None:
        counterexamples = [
            (
                "",
                "def run():\n"
                "    global seen\n"
                "    try:\n"
                "        raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "    except* ValueError:\n"
                "        tok = ROLE.set('admin')\n"
                "        try:\n"
                "            if True:\n"
                "                def clobber():\n"
                "                    nonlocal tok\n"
                "                    tok = None\n"
                "                clobber()\n"
                "        finally:\n"
                "            ROLE.reset(tok)\n"
                "    except* KeyError:\n"
                "        seen = ROLE.get()\n"
                "run()\n",
            ),
            (
                "",
                "def run():\n"
                "    global seen\n"
                "    try:\n"
                "        raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "    except* ValueError:\n"
                "        tok = None\n"
                "        def clobber():\n"
                "            nonlocal tok\n"
                "            tok = None\n"
                "        tok = ROLE.set('admin')\n"
                "        try:\n"
                "            clobber()\n"
                "        finally:\n"
                "            ROLE.reset(tok)\n"
                "    except* KeyError:\n"
                "        seen = ROLE.get()\n"
                "run()\n",
            ),
            (
                "box = [ROLE]",
                "orig = box[0]\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = box[0].set('admin')\n"
                "    try:\n"
                "        box.pop()\n"
                "    finally:\n"
                "        box[0].reset(tok)\n"
                "except* KeyError:\n"
                "    seen = orig.get()\n",
            ),
            (
                "class H: pass\nh = H()\nh.var = ROLE",
                "orig = h.var\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    tok = h.var.set('admin')\n"
                "    try:\n"
                "        setattr(h, 'var', OTHER)\n"
                "    finally:\n"
                "        h.var.reset(tok)\n"
                "except* KeyError:\n"
                "    seen = orig.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    (s := ROLE.set)('admin')\n"
                "except* KeyError:\n"
                "    seen = [ROLE.get][0]()\n",
            ),
            (
                "",
                "c = contextvars.copy_context()\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    setter = ROLE.set\n"
                "    c.run(setter, 'admin')\n"
                "except* KeyError:\n"
                "    getter = ROLE.get\n"
                "    seen = c.run(getter)\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    contextvars.ContextVar.set(ROLE, 'admin')\n"
                "except* KeyError:\n"
                "    seen = contextvars.ContextVar.get(ROLE)\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    operator.methodcaller('set', 'admin')(ROLE)\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "d = {'k': ROLE}",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    d['k'].set('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "ext_ctx = contextvars.copy_context()",
                "def handle(shared_ctx):\n"
                "    global seen\n"
                "    try:\n"
                "        raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "    except* ValueError:\n"
                "        shared_ctx.run(ROLE.set, 'admin')\n"
                "    except* KeyError:\n"
                "        seen = shared_ctx.run(ROLE.get)\n"
                "handle(ext_ctx)\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), TypeError(), KeyError()])\n"
                "except* ValueError:\n"
                "    ROLE.set('admin')\n"
                "except* TypeError:\n"
                "    c = contextvars.copy_context()\n"
                "except* KeyError:\n"
                "    seen = c.run(ROLE.get)\n",
            ),
        ]
        for setup_code, body_code in counterexamples:
            with self.subTest(body=body_code[:60]):
                self._assert_leak_and_rejected(body_code, setup_code)

    def test_sg9_taskgroup_and_call_soon_context_differential_soundness_and_zero_fp(self) -> None:
        leaky_tg_shared = (
            "async def f(asyncio, ROLE, copy_context):\n"
            "    c = copy_context()\n"
            "    async def h0():\n"
            "        ROLE.set('admin')\n"
            "    async def h1():\n"
            "        return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h0(), context=c)\n"
            "    except* KeyError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h1(), context=c)\n"
        )
        leaky_call_soon_shared = (
            "async def f(loop, ROLE, copy_context):\n"
            "    c = copy_context()\n"
            "    def set_cb():\n"
            "        ROLE.set('admin')\n"
            "    def get_cb():\n"
            "        return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        loop.call_soon(set_cb, context=c)\n"
            "    except* KeyError:\n"
            "        loop.call_soon(get_cb, context=c)\n"
        )
        for leaky_src in (leaky_tg_shared, leaky_call_soon_shared):
            self.assertEqual(audit_python_trystar_v2(leaky_src)["verdict"], "REJECT", leaky_src)
            self.assertEqual(check_python_source(leaky_src).verdict, "REJECT", leaky_src)
            self.assertEqual(check_python_source_v3(leaky_src).verdict, "REJECT", leaky_src)

        safe_tg_default = (
            "async def f(asyncio, ROLE):\n"
            "    async def h0():\n"
            "        ROLE.set('admin')\n"
            "    async def h1():\n"
            "        return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h0())\n"
            "    except* KeyError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h1())\n"
        )
        safe_tg_explicit_copy = (
            "async def f(asyncio, ROLE, copy_context):\n"
            "    async def h0():\n"
            "        ROLE.set('admin')\n"
            "    async def h1():\n"
            "        return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h0(), context=copy_context())\n"
            "    except* KeyError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h1(), context=copy_context())\n"
        )
        safe_tg_rebound_local = (
            "async def f(asyncio, ROLE, copy_context):\n"
            "    async def h0():\n"
            "        ROLE.set('admin')\n"
            "    async def h1():\n"
            "        return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        c = copy_context()\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h0(), context=c)\n"
            "    except* KeyError:\n"
            "        c = copy_context()\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(h1(), context=c)\n"
        )
        for safe_src in (safe_tg_default, safe_tg_explicit_copy, safe_tg_rebound_local):
            self.assertEqual(audit_python_trystar_v2(safe_src)["verdict"], "ACCEPT", safe_src)
            self.assertEqual(check_python_source(safe_src).verdict, "ACCEPT", safe_src)
            self.assertEqual(check_python_source_v3(safe_src).verdict, "ACCEPT", safe_src)

        rt_ns = {"asyncio": asyncio, "contextvars": contextvars}
        rt_async = (
            "cv = contextvars.ContextVar('cv_tg', default='guest')\n"
            "async def _run():\n"
            "    tk = cv.set('guest')\n"
            "    seen_shared = 'guest'\n"
            "    seen_default = 'admin'\n"
            "    try:\n"
            "        c = contextvars.copy_context()\n"
            "        async def w(): cv.set('admin')\n"
            "        async def r_sh():\n"
            "            nonlocal seen_shared\n"
            "            seen_shared = cv.get()\n"
            "        async def r_def():\n"
            "            nonlocal seen_default\n"
            "            seen_default = cv.get()\n"
            "        try:\n"
            "            raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "        except* ValueError:\n"
            "            async with asyncio.TaskGroup() as tg:\n"
            "                tg.create_task(w(), context=c)\n"
            "        except* KeyError:\n"
            "            async with asyncio.TaskGroup() as tg:\n"
            "                tg.create_task(r_sh(), context=c)\n"
            "        try:\n"
            "            raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "        except* ValueError:\n"
            "            async with asyncio.TaskGroup() as tg:\n"
            "                tg.create_task(w())\n"
            "        except* KeyError:\n"
            "            async with asyncio.TaskGroup() as tg:\n"
            "                tg.create_task(r_def())\n"
            "    finally:\n"
            "        cv.reset(tk)\n"
            "    return seen_shared, seen_default\n"
            "out = asyncio.run(_run())\n"
        )
        exec(compile(rt_async, "<tg_rt>", "exec"), rt_ns)
        self.assertEqual(rt_ns["out"], ("admin", "guest"))

    def test_property_based_2000_differential_no_false_negatives(self) -> None:
        rng = random.Random(20261129)
        write_templates = [
            "ROLE.set('admin')",
            "setter = ROLE.set\n        setter('admin')",
            "getattr(ROLE, 'set')('admin')",
            "contextvars.ContextVar.set(ROLE, 'admin')",
            "box = [ROLE]\n        box[0].set('admin')",
            "tok = ROLE.set('admin')\n        try:\n            pass\n        finally:\n            assert False\n            ROLE.reset(tok)",
            "tok = ROLE.set('admin')\n        try:\n            import math as tok\n        finally:\n            ROLE.reset(tok)",
            "copy_context().run(ROLE.set, 'admin')",
            "tok = ROLE.set('admin')\n        try:\n            pass\n        finally:\n            pass\n            ROLE.reset(tok)",
        ]
        read_templates = [
            "seen = ROLE.get()",
            "getter = ROLE.get\n        seen = getter()",
            "seen = getattr(ROLE, 'get')()",
            "seen = copy_context().run(ROLE.get)",
            "seen = OTHER.get()",
        ]

        false_negatives = 0
        leaks_seen = 0
        for _ in range(2000):
            w_t = rng.choice(write_templates)
            r_t = rng.choice(read_templates)
            body = (
                "copy_context = contextvars.copy_context\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                f"    if True:\n        {w_t}\n"
                "except* KeyError:\n"
                f"    if True:\n        {r_t}\n"
            )
            rt_val = _run_cpython_trystar_probe(body)
            verdict = audit_python_trystar_v2(body)["verdict"]
            if rt_val == "admin":
                leaks_seen += 1
                if verdict != "REJECT":
                    false_negatives += 1
        self.assertGreater(leaks_seen, 800)
        self.assertEqual(false_negatives, 0)

    def test_sarif_export_and_self_ast_cleanliness(self) -> None:
        for rel in (
            "proofgate/trystar_contextvar_gate.py",
            "tests/test_trystar_v22_hardened_gate.py",
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, rel)

        leaky = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    getattr(ROLE, 'set')('admin')\n"
            "except* KeyError:\n"
            "    _ = ROLE.get()\n"
        )
        res = check_python_source(leaky)
        s_findings = findings_from_gate_result(res, artifact_uri="pkg/v22_demo.py", source=leaky)
        sarif = export_sarif(s_findings)
        rule_ids = [r["ruleId"] for r in sarif["runs"][0]["results"]]
        self.assertIn("PG-OCEMI-TRYSTAR-CTX-01", rule_ids)


if __name__ == "__main__":
    unittest.main()
