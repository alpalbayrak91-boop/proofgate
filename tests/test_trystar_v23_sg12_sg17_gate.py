# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Differential CPython 3.11+, zero-FP, property-based, SARIF, and Lean 4.36.0 `--trust=0`
test suite for PG-OCEMI-TRYSTAR-CTX-01 v2.3.0 (closing EYLEM-737 SG-12..SG-17).

Python 3.10 parse-safe (PEP 654 `except*` snippets are parsed/compiled dynamically on Python 3.11+).
"""
from __future__ import annotations

import ast
import asyncio
import contextlib
import contextvars
import functools
import operator
import os
import pathlib
import random
import shutil
import subprocess
import unittest

from proofgate import check_python_source, export_sarif, findings_from_gate_result
from proofgate.ast_v3_hardened_gate import check_python_source_v3
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.trystar_contextvar_gate import (
    TRYSTAR_V23_VERSION,
    TRYSTAR_V2_VERSION,
    audit_python_trystar_v2,
    audit_python_trystar_v23,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


def _run_cpython_v23_probe(body_code: str, setup_code: str = "") -> str:
    ns = {
        "contextvars": contextvars,
        "contextlib": contextlib,
        "functools": functools,
        "operator": operator,
        "asyncio": asyncio,
    }
    program = (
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
    exec(compile(program, "<trystar_v23_probe>", "exec"), ns)
    return str(ns["seen"])


class TestTryStarV23FormalAndHygiene(unittest.TestCase):
    def test_versions_and_v23_lean_static_hygiene(self) -> None:
        self.assertEqual(TRYSTAR_V2_VERSION, "2.2.0")
        self.assertEqual(TRYSTAR_V23_VERSION, "2.3.0")

        for rel in (
            "proofgate/trystar_contextvar_gate.py",
            "tests/test_trystar_v23_sg12_sg17_gate.py",
            "formal/ProofGateTryStarContextVarV23Soundness.lean",
        ):
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), rel)
            txt = fpath.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, rel)

        lean_src = (REPO_ROOT / "formal" / "ProofGateTryStarContextVarV23Soundness.lean").read_text(encoding="utf-8")
        res = check_lean_source_v3(
            lean_src,
            strict=True,
            check_g30_junk_guards=True,
            check_g30_polarity_junk=True,
            require_all_print_axioms=True,
        )
        self.assertEqual(res.verdict, "ACCEPT", res.violations)
        self.assertGreaterEqual(res.theorem_count, 20)
        self.assertTrue(res.has_auto_implicit_false)

    def test_formal_trystar_v23_lean_trust0_kernel_replay(self) -> None:
        lean_bin = _find_lean_binary()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        if lean_bin is None:
            if require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
            self.skipTest("lean binary not installed in this environment")

        fpath = REPO_ROOT / "formal" / "ProofGateTryStarContextVarV23Soundness.lean"
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(fpath)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"ProofGateTryStarContextVarV23Soundness.lean failed:\n{proc.stdout}\n{proc.stderr}",
        )
        combined = proc.stdout + proc.stderr
        self.assertNotIn("sorryAx", combined)
        self.assertNotIn("Quot.sound", combined)
        for idx in range(1, 21):
            prefix = f"'ProofGateTryStarV23.thm{idx:02d}_"
            self.assertIn(prefix, proc.stdout)


@unittest.skipUnless(hasattr(ast, "TryStar"), "PEP 654 ast.TryStar requires Python 3.11+")
class TestTryStarV23SG12ToSG17Closures(unittest.TestCase):
    def _assert_leak_and_rejected(self, body_code: str, setup_code: str = "") -> None:
        full_src = (setup_code + "\n" + body_code).strip() + "\n"
        rt_seen = _run_cpython_v23_probe(body_code, setup_code)
        self.assertEqual(rt_seen, "admin", f"Expected runtime leak 'admin', got {rt_seen!r} for:\n{full_src}")

        res_v23 = audit_python_trystar_v23(full_src)
        self.assertEqual(res_v23["version"], "2.3.0")
        self.assertEqual(res_v23["verdict"], "REJECT", f"Expected v2.3.0 REJECT on:\n{full_src}")
        self.assertGreaterEqual(res_v23["violation_count"], 1)

        self.assertEqual(audit_python_trystar_v2(full_src)["verdict"], "REJECT", full_src)
        res_ast = check_python_source(full_src)
        self.assertEqual(res_ast.verdict, "REJECT", full_src)
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res_ast.violations)

        res_v3 = check_python_source_v3(full_src)
        self.assertEqual(res_v3.verdict, "REJECT", full_src)
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res_v3.violations)

    def test_sg12_walrus_receiver_and_alias_bypasses_closed(self) -> None:
        cases = [
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    (alias := ROLE).set('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    _ = (alias := ROLE)\n"
                "    alias.set('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    ROLE.set('admin')\n"
                "    _ = (alias := ROLE)\n"
                "except* KeyError:\n"
                "    seen = alias.get()\n",
            ),
        ]
        for setup_code, body_code in cases:
            with self.subTest(body=body_code[:60]):
                self._assert_leak_and_rejected(body_code, setup_code)

    def test_sg13_inline_and_nested_container_subscripts_closed(self) -> None:
        cases = [
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    {'k': [ROLE]}['k'][0].set('admin')\n"
                "except* KeyError:\n"
                "    seen = {'k': [ROLE.get]}['k'][0]()\n",
            ),
            (
                "d = {'k': [ROLE]}",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    d['k'][0].set('admin')\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "d = {'g': [ROLE.get]}",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    [ROLE][0].set('admin')\n"
                "except* KeyError:\n"
                "    seen = d['g'][0]()\n",
            ),
        ]
        for setup_code, body_code in cases:
            with self.subTest(body=body_code[:60]):
                self._assert_leak_and_rejected(body_code, setup_code)

    def test_sg14_functools_partial_callables_closed(self) -> None:
        cases = [
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    p = functools.partial(ROLE.set, 'admin')\n"
                "    p()\n"
                "except* KeyError:\n"
                "    seen = functools.partial(ROLE.get)()\n",
            ),
            (
                "",
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    functools.partial(contextvars.ContextVar.set, ROLE, 'admin')()\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "def helper_set(val):\n"
                "    ROLE.set(val)\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    p = functools.partial(helper_set, 'admin')\n"
                "    p()\n"
                "except* KeyError:\n"
                "    seen = ROLE.get()\n",
            ),
            (
                "",
                "c = contextvars.copy_context()\n"
                "try:\n"
                "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                "except* ValueError:\n"
                "    c.run(functools.partial(ROLE.set, 'admin'))\n"
                "except* KeyError:\n"
                "    seen = c.run(functools.partial(ROLE.get))\n",
            ),
        ]
        for setup_code, body_code in cases:
            with self.subTest(body=body_code[:60]):
                self._assert_leak_and_rejected(body_code, setup_code)

    def test_sg15_walrus_shared_copy_context_closed(self) -> None:
        body_sync = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), TypeError()])\n"
            "except* ValueError:\n"
            "    (c := contextvars.copy_context()).run(ROLE.set, 'admin')\n"
            "except* TypeError:\n"
            "    seen = c.run(ROLE.get)\n"
        )
        self._assert_leak_and_rejected(body_sync)

        leaky_async_walrus = (
            "async def f(asyncio, ROLE, copy_context):\n"
            "    async def w(): ROLE.set('admin')\n"
            "    async def r(): return ROLE.get()\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(w(), context=(c := copy_context()))\n"
            "    except* KeyError:\n"
            "        async with asyncio.TaskGroup() as tg:\n"
            "            tg.create_task(r(), context=c)\n"
        )
        self.assertEqual(audit_python_trystar_v23(leaky_async_walrus)["verdict"], "REJECT")
        self.assertEqual(check_python_source_v3(leaky_async_walrus).verdict, "REJECT")

    def test_sg16_generator_yield_suspension_inside_try_finally_closed(self) -> None:
        body_gen = (
            "def leaky_gen():\n"
            "    tok = ROLE.set('admin')\n"
            "    try:\n"
            "        yield 1\n"
            "    finally:\n"
            "        ROLE.reset(tok)\n"
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), TypeError()])\n"
            "except* ValueError:\n"
            "    g = leaky_gen()\n"
            "    next(g)\n"
            "except* TypeError:\n"
            "    seen = ROLE.get()\n"
        )
        self._assert_leak_and_rejected(body_gen)

        body_inline_gen = (
            "def inner_gen():\n"
            "    tok = ROLE.set('admin')\n"
            "    try:\n"
            "        yield 1\n"
            "    finally:\n"
            "        ROLE.reset(tok)\n"
            "def delegating_gen():\n"
            "    yield from inner_gen()\n"
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), TypeError()])\n"
            "except* ValueError:\n"
            "    g = delegating_gen()\n"
            "    for _ in g:\n"
            "        break\n"
            "except* TypeError:\n"
            "    seen = ROLE.get()\n"
        )
        self._assert_leak_and_rejected(body_inline_gen)

    def test_sg17_finalbody_and_nested_trystar_reraise_closed(self) -> None:
        body_final = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError()])\n"
            "except* ValueError:\n"
            "    ROLE.set('admin')\n"
            "finally:\n"
            "    seen = ROLE.get()\n"
        )
        self._assert_leak_and_rejected(body_final)

        body_nested_reraise = (
            "try:\n"
            "    try:\n"
            "        raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "    except* ValueError:\n"
            "        ROLE.set('admin')\n"
            "except* KeyError:\n"
            "    seen = ROLE.get()\n"
        )
        self._assert_leak_and_rejected(body_nested_reraise)

    def test_zero_false_positives_t10_to_t14_and_orelse(self) -> None:
        safe_ephemeral_partial = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    contextvars.copy_context().run(functools.partial(ROLE.set, 'admin'))\n"
            "except* KeyError:\n"
            "    seen = ROLE.get()\n"
        )
        safe_closing_gen = (
            "def safe_gen():\n"
            "    tok = ROLE.set('admin')\n"
            "    try:\n"
            "        yield 1\n"
            "    finally:\n"
            "        ROLE.reset(tok)\n"
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    with contextlib.closing(safe_gen()) as g:\n"
            "        next(g)\n"
            "except* KeyError:\n"
            "    seen = ROLE.get()\n"
        )
        safe_walrus_rebind = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    (c := contextvars.copy_context()).run(ROLE.set, 'admin')\n"
            "except* KeyError:\n"
            "    seen = (c := contextvars.copy_context()).run(ROLE.get)\n"
        )
        safe_disjoint_inline = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
            "except* ValueError:\n"
            "    {'a': [ROLE]}['a'][0].set('admin')\n"
            "except* KeyError:\n"
            "    _ = {'b': [OTHER]}['b'][0].get()\n"
            "    seen = 'guest'\n"
        )
        safe_orelse = (
            "try:\n"
            "    pass\n"
            "except* ValueError:\n"
            "    ROLE.set('admin')\n"
            "else:\n"
            "    seen = ROLE.get()\n"
        )
        for body in (
            safe_ephemeral_partial,
            safe_closing_gen,
            safe_walrus_rebind,
            safe_disjoint_inline,
            safe_orelse,
        ):
            with self.subTest(body=body[:60]):
                rt_seen = _run_cpython_v23_probe(body)
                self.assertEqual(rt_seen, "guest", body)
                self.assertEqual(audit_python_trystar_v23(body)["verdict"], "ACCEPT", body)
                self.assertEqual(check_python_source(body).verdict, "ACCEPT", body)
                self.assertEqual(check_python_source_v3(body).verdict, "ACCEPT", body)

    def test_pbt_1500_v23_differential_zero_false_negatives_and_sarif(self) -> None:
        rng = random.Random(20261204)
        write_templates = [
            "(alias := ROLE).set('admin')",
            "{'k': [ROLE]}['k'][0].set('admin')",
            "p = functools.partial(ROLE.set, 'admin')\n        p()",
            "(c := contextvars.copy_context()).run(ROLE.set, 'admin')",
            "g = _leaky_gen()\n        next(g)",
            "contextvars.copy_context().run(functools.partial(ROLE.set, 'admin'))",
            "with contextlib.closing(_leaky_gen()) as g:\n            next(g)",
        ]
        read_templates = [
            "seen = ROLE.get()",
            "seen = {'k': [ROLE.get]}['k'][0]()",
            "seen = functools.partial(ROLE.get)()",
            "seen = c.run(ROLE.get) if 'c' in locals() else ROLE.get()",
            "seen = OTHER.get()",
        ]
        setup = (
            "def _leaky_gen():\n"
            "    tok = ROLE.set('admin')\n"
            "    try:\n"
            "        yield 1\n"
            "    finally:\n"
            "        ROLE.reset(tok)\n"
        )
        false_negatives = 0
        leaks_seen = 0
        for _ in range(1500):
            w_t = rng.choice(write_templates)
            r_t = rng.choice(read_templates)
            body = (
                setup
                + "try:\n"
                + "    raise ExceptionGroup('e', [ValueError(), KeyError()])\n"
                + "except* ValueError:\n"
                + f"    if True:\n        {w_t}\n"
                + "except* KeyError:\n"
                + f"    if True:\n        {r_t}\n"
            )
            rt_val = _run_cpython_v23_probe(body)
            verdict = audit_python_trystar_v23(body)["verdict"]
            if rt_val == "admin":
                leaks_seen += 1
                if verdict != "REJECT":
                    false_negatives += 1
        self.assertGreater(leaks_seen, 600)
        self.assertEqual(false_negatives, 0)

        sg17_final = (
            "try:\n"
            "    raise ExceptionGroup('e', [ValueError()])\n"
            "except* ValueError:\n"
            "    ROLE.set('admin')\n"
            "finally:\n"
            "    _ = ROLE.get()\n"
        )
        res = check_python_source(sg17_final)
        sarif = export_sarif(findings_from_gate_result(res, artifact_uri="pkg/v23_final.py", source=sg17_final))
        self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-OCEMI-TRYSTAR-CTX-01")


if __name__ == "__main__":
    unittest.main()
