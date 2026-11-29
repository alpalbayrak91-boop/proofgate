# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, CPython 3.11+ runtime differential, and SARIF v2.1.0 tests for PG-OCEMI-TRYSTAR-CTX-01 v2.1 in ProofGate AST Gate.

Python 3.10 parse-safe (PEP 654 runtime snippets are compiled dynamically under Python 3.11+).
"""
from __future__ import annotations

import ast
import contextvars
import unittest

from proofgate import check_python_source, export_sarif, findings_from_gate_result
from proofgate.ast_v3_hardened_gate import check_python_source_v3
from proofgate.trystar_contextvar_gate import TRYSTAR_V2_VERSION, audit_python_trystar_v2


@unittest.skipUnless(hasattr(ast, "TryStar"), "PEP 654 ast.TryStar requires Python 3.11+")
class TestTryStarContextVarAstGate(unittest.TestCase):
    def test_ast_gate_rejects_leaky_trystar_and_exports_sarif_rule(self) -> None:
        leaky = (
            "def handle(step, ctx_tenant, ctx_depth):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        ctx_tenant.set('admin')\n"
            "        ctx_depth.set(1)\n"
            "    except* KeyError:\n"
            "        x = ctx_tenant.get()\n"
            "        ctx_depth.set(2)\n"
            "        return x\n"
        )
        res = check_python_source(leaky)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res.violations)

        v3_res = check_python_source_v3(leaky)
        self.assertEqual(v3_res.verdict, "REJECT")
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", v3_res.violations)

        s_findings = findings_from_gate_result(res, artifact_uri="pkg/handler.py", source=leaky)
        sarif = export_sarif(s_findings)
        results = sarif["runs"][0]["results"]
        self.assertEqual(len(results), 1)
        self.assertEqual(results[0]["ruleId"], "PG-OCEMI-TRYSTAR-CTX-01")
        self.assertEqual(results[0]["locations"][0]["physicalLocation"]["region"]["startLine"], 7)
        self.assertEqual(TRYSTAR_V2_VERSION, "2.1.0")

    def test_d1a_bare_copy_context_and_d1b_late_run_rejected_matching_cpython(self) -> None:
        d1a_src = (
            "def run_d1a(step, ctx_tenant, copy_context):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        copy_context()\n"
            "        ctx_tenant.set('admin')\n"
            "    except* KeyError:\n"
            "        copy_context()\n"
            "        return ctx_tenant.get()\n"
        )
        d1b_src = (
            "def run_d1b(step, ctx_tenant, copy_context):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        ctx_tenant.set('admin')\n"
            "    except* KeyError:\n"
            "        return copy_context().run(ctx_tenant.get)\n"
        )
        for src in (d1a_src, d1b_src):
            self.assertEqual(check_python_source(src).verdict, "REJECT")
            self.assertEqual(check_python_source_v3(src).verdict, "REJECT")

        rt_ns = {"contextvars": contextvars}
        rt_code = (
            "cv = contextvars.ContextVar('cv', default='guest')\n"
            "tk = cv.set('guest')\n"
            "seen = 'guest'\n"
            "try:\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError('v'), KeyError('k')])\n"
            "    except* ValueError:\n"
            "        contextvars.copy_context()\n"
            "        cv.set('admin')\n"
            "    except* KeyError:\n"
            "        contextvars.copy_context()\n"
            "        seen = cv.get()\n"
            "finally:\n"
            "    cv.reset(tk)\n"
        )
        exec(compile(rt_code, "<d1a_rt>", "exec"), rt_ns)
        self.assertEqual(rt_ns["seen"], "admin")

    def test_d2_qualified_subscript_alias_and_d4b_missing_finally_rejected(self) -> None:
        bad_samples = [
            (
                "def f(step, holder):\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        holder.ctx.set('admin')\n"
                "    except* KeyError:\n"
                "        _ = holder.ctx.get()\n"
            ),
            (
                "def f(step, slots):\n"
                "    a = slots['tenant']\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        a.set('admin')\n"
                "    except* KeyError:\n"
                "        _ = slots['tenant'].get()\n"
            ),
            (
                "def f(step, ctx):\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        tok = ctx.set('admin')\n"
                "        try:\n"
                "            step()\n"
                "            ctx.reset(tok)\n"
                "        except RuntimeError:\n"
                "            pass\n"
                "    except* KeyError:\n"
                "        _ = ctx.get()\n"
            ),
        ]
        for src in bad_samples:
            self.assertEqual(check_python_source(src).verdict, "REJECT", src)
            self.assertEqual(check_python_source_v3(src).verdict, "REJECT", src)

    def test_v21_d5_d6_d7_runtime_differential_soundness_closures(self) -> None:
        d5_src = (
            "def f(step, cv):\n"
            "    def helper():\n"
            "        tok = cv.set('admin')\n"
            "        try:\n"
            "            step()\n"
            "        finally:\n"
            "            return 'early'\n"
            "            cv.reset(tok)\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        helper()\n"
            "    except* KeyError:\n"
            "        return cv.get()\n"
        )
        d6a_src = (
            "def f(step, cv, copy_context):\n"
            "    c = copy_context()\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        def _h0():\n"
            "            cv.set('admin')\n"
            "        c.run(_h0)\n"
            "    except* KeyError:\n"
            "        def _h1():\n"
            "            return cv.get()\n"
            "        return c.run(_h1)\n"
        )
        d6b_src = (
            "def f(step, cv, copy_context):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        c = copy_context()\n"
            "        def _h0():\n"
            "            cv.set('admin')\n"
            "        c.run(_h0)\n"
            "    except* KeyError:\n"
            "        def _h1():\n"
            "            return cv.get()\n"
            "        return c.run(_h1)\n"
        )
        d7a_src = (
            "def f(step, cv):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        tok = cv.set('admin')\n"
            "        try:\n"
            "            del tok\n"
            "        finally:\n"
            "            cv.reset(tok)\n"
            "    except* KeyError:\n"
            "        return cv.get()\n"
        )
        d7b_src = (
            "def f(step, cv, other_cv):\n"
            "    a = cv\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        tok = a.set('admin')\n"
            "        try:\n"
            "            a = other_cv\n"
            "        finally:\n"
            "            a.reset(tok)\n"
            "    except* KeyError:\n"
            "        return cv.get()\n"
        )
        d7c_src = (
            "def f(step, cv, x):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        tok = cv.set('admin')\n"
            "        try:\n"
            "            match x:\n"
            "                case tok:\n"
            "                    pass\n"
            "        finally:\n"
            "            cv.reset(tok)\n"
            "    except* KeyError:\n"
            "        return cv.get()\n"
        )
        for src in (d5_src, d6a_src, d6b_src, d7a_src, d7b_src, d7c_src):
            self.assertEqual(check_python_source(src).verdict, "REJECT", src)
            self.assertEqual(check_python_source_v3(src).verdict, "REJECT", src)
            self.assertEqual(audit_python_trystar_v2(src)["verdict"], "REJECT", src)

        rt_ns = {"contextvars": contextvars}
        rt_v21 = (
            "cv = contextvars.ContextVar('cv_v21', default='guest')\n"
            "tk = cv.set('guest')\n"
            "try:\n"
            "    c_shared = contextvars.copy_context()\n"
            "    seen_leaky = 'guest'\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError('v'), KeyError('k')])\n"
            "    except* ValueError:\n"
            "        c_shared.run(cv.set, 'admin')\n"
            "    except* KeyError:\n"
            "        seen_leaky = c_shared.run(cv.get)\n"
            "    seen_safe = 'admin'\n"
            "    try:\n"
            "        raise ExceptionGroup('eg', [ValueError('v'), KeyError('k')])\n"
            "    except* ValueError:\n"
            "        c_local = contextvars.copy_context()\n"
            "        c_local.run(cv.set, 'admin')\n"
            "    except* KeyError:\n"
            "        c_local = contextvars.copy_context()\n"
            "        seen_safe = c_local.run(cv.get)\n"
            "finally:\n"
            "    cv.reset(tk)\n"
        )
        exec(compile(rt_v21, "<v21_rt>", "exec"), rt_ns)
        self.assertEqual(rt_ns["seen_leaky"], "admin")
        self.assertEqual(rt_ns["seen_safe"], "guest")

    def test_sound_copy_context_run_try_finally_reset_and_uncalled_def_accepted(self) -> None:
        clean_samples = [
            (
                "def f(step, ctx_tenant, copy_context):\n"
                "    out = []\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError as e1:\n"
                "        def _h0(eg):\n"
                "            ctx_tenant.set('admin')\n"
                "            out.append(ctx_tenant.get())\n"
                "        copy_context().run(_h0, e1)\n"
                "    except* KeyError as e2:\n"
                "        def _h1(eg):\n"
                "            out.append(ctx_tenant.get())\n"
                "        copy_context().run(_h1, e2)\n"
                "    return out\n"
            ),
            (
                "def f(step, ctx_tenant, copy_context):\n"
                "    out = []\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        c = copy_context()\n"
                "        c.run(ctx_tenant.set, 'admin')\n"
                "    except* KeyError:\n"
                "        c = copy_context()\n"
                "        out.append(c.run(ctx_tenant.get))\n"
                "    return out\n"
            ),
            (
                "def f(step, ctx_tenant, copy_context):\n"
                "    c = copy_context()\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        c.run(ctx_tenant.set, 'admin')\n"
                "    except* KeyError:\n"
                "        return ctx_tenant.get()\n"
            ),
            (
                "def f(step, ctx_tenant):\n"
                "    out = []\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        tok = ctx_tenant.set('admin')\n"
                "        try:\n"
                "            out.append(ctx_tenant.get())\n"
                "        finally:\n"
                "            ctx_tenant.reset(tok)\n"
                "    except* KeyError:\n"
                "        out.append(ctx_tenant.get())\n"
                "    return out\n"
            ),
            (
                "def f(step, ctx_tenant):\n"
                "    out = []\n"
                "    try:\n"
                "        step()\n"
                "    except* ValueError:\n"
                "        def _uncalled():\n"
                "            ctx_tenant.set('admin')\n"
                "        out.append('v')\n"
                "    except* KeyError:\n"
                "        out.append(ctx_tenant.get())\n"
                "    return out\n"
            ),
        ]
        for src in clean_samples:
            self.assertEqual(check_python_source(src).verdict, "ACCEPT", src)
            self.assertEqual(check_python_source_v3(src).verdict, "ACCEPT", src)
            self.assertEqual(audit_python_trystar_v2(src)["verdict"], "ACCEPT", src)


if __name__ == "__main__":
    unittest.main()
