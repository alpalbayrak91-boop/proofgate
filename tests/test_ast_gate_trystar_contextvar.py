# SPDX-License-Identifier: MIT
"""Tests for PG-OCEMI-TRYSTAR-CTX-01 (PEP 654 ast.TryStar ContextVar isolation) in proofgate.ast_gate."""
from __future__ import annotations

import ast
import unittest

from proofgate.ast_gate import (
    TRYSTAR_CONTEXTVAR_RULE_ID,
    audit_trystar_contextvar_isolation,
    check_python_cloak_ast_v2,
    check_python_source,
)
from proofgate.sarif_export import export_sarif, findings_from_gate_result


@unittest.skipUnless(hasattr(ast, "TryStar"), "PEP 654 ast.TryStar requires Python 3.11+")
class TestAstGateTryStarContextVar(unittest.TestCase):
    def test_detects_cross_clause_read_and_write_after_write_parity(self) -> None:
        leaky_src = (
            "try:\n"
            "    step()\n"
            "except* ValueError as e1:\n"
            "    ctx_tenant.set('admin')\n"
            "    ctx_depth.set(1)\n"
            "except* KeyError as e2:\n"
            "    x = ctx_tenant.get()\n"
            "    ctx_depth.set(2)\n"
            "except* TimeoutError as e3:\n"
            "    y = ctx_depth.get()\n"
        )
        res = check_python_source(leaky_src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK")
        self.assertEqual(res.violations, ["REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK"])
        self.assertEqual(len(res.findings), 2)

        f0, f1 = res.findings
        self.assertEqual(f0["rule_id"], TRYSTAR_CONTEXTVAR_RULE_ID)
        self.assertEqual(f0["handler_index"], 1)
        self.assertEqual(f0["line"], 6)
        self.assertEqual(f0["cross_read_after_write"], ["ctx_tenant"])
        self.assertEqual(f0["cross_write_after_write"], ["ctx_depth"])

        self.assertEqual(f1["rule_id"], TRYSTAR_CONTEXTVAR_RULE_ID)
        self.assertEqual(f1["handler_index"], 2)
        self.assertEqual(f1["line"], 9)
        self.assertEqual(f1["cross_read_after_write"], ["ctx_depth"])
        self.assertEqual(f1["cross_write_after_write"], [])

        v2 = check_python_cloak_ast_v2(leaky_src)
        self.assertEqual(v2["verdict"], "REJECT")
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", v2["violations"])

    def test_accepts_copy_context_isolated_handlers(self) -> None:
        clean_src = (
            "try:\n"
            "    step()\n"
            "except* ValueError as e1:\n"
            "    def _h0(eg):\n"
            "        ctx_tenant.set('admin')\n"
            "    copy_context().run(_h0, e1)\n"
            "except* KeyError as e2:\n"
            "    def _h1(eg):\n"
            "        return ctx_tenant.get()\n"
            "    contextvars.copy_context().run(_h1, e2)\n"
        )
        res = check_python_source(clean_src)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.findings, [])

        bare_src = (
            "try:\n"
            "    step()\n"
            "except* ValueError as e1:\n"
            "    copy_context()\n"
            "    ctx_tenant.set('admin')\n"
            "except* KeyError as e2:\n"
            "    contextvars.copy_context()\n"
            "    x = ctx_tenant.get()\n"
        )
        res_bare = check_python_source(bare_src)
        self.assertEqual(res_bare.verdict, "REJECT")
        self.assertEqual(res_bare.primary_code, "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK")

    def test_detects_dotted_contextvar_and_reset_mutation(self) -> None:
        src = (
            "def handle(self):\n"
            "    try:\n"
            "        work()\n"
            "    except* ValueError:\n"
            "        tok = self.ctx_scope.set('elevated')\n"
            "    except* RuntimeError:\n"
            "        self.ctx_scope.reset(tok)\n"
            "        v = self.ctx_scope.get()\n"
            "        return v\n"
        )
        res = check_python_source(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK")
        self.assertEqual(res.findings[0]["cross_read_after_write"], ["self.ctx_scope"])
        self.assertEqual(res.findings[0]["cross_write_after_write"], ["self.ctx_scope"])

    def test_scope_isolation_ignores_nested_def_and_disjoint_vars(self) -> None:
        clean_src = (
            "def run(cache):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        ctx_a.set(1)\n"
            "    except* KeyError:\n"
            "        def deferred():\n"
            "            return ctx_a.get()\n"
            "        return ctx_b.get(), cache.get('k'), deferred\n"
        )
        res = check_python_source(clean_src)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(audit_trystar_contextvar_isolation(ast.parse(clean_src)), [])

    def test_nested_trystar_audited_independently(self) -> None:
        nested_src = (
            "try:\n"
            "    outer()\n"
            "except* ValueError:\n"
            "    try:\n"
            "        inner()\n"
            "    except* KeyError:\n"
            "        ctx_inner.set(1)\n"
            "    except* IndexError:\n"
            "        z = ctx_inner.get()\n"
        )
        res = check_python_source(nested_src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(len(res.findings), 1)
        self.assertEqual(res.findings[0]["cross_read_after_write"], ["ctx_inner"])

    def test_opt_out_flag_and_sarif_v210_export(self) -> None:
        leaky_src = (
            "try:\n"
            "    step()\n"
            "except* ValueError:\n"
            "    ctx_tenant.set('admin')\n"
            "except* KeyError:\n"
            "    val = ctx_tenant.get()\n"
        )
        opt_out = check_python_source(leaky_src, check_trystar_contextvar=False)
        self.assertEqual(opt_out.verdict, "ACCEPT")

        res = check_python_source(leaky_src)
        sarif_findings = findings_from_gate_result(res, artifact_uri="pkg/trystar_demo.py", source=leaky_src)
        sarif = export_sarif(sarif_findings)
        results = sarif["runs"][0]["results"]
        self.assertEqual(len(results), 1)
        self.assertEqual(results[0]["ruleId"], "PG-OCEMI-TRYSTAR-CTX-01")
        self.assertEqual(results[0]["locations"][0]["physicalLocation"]["region"]["startLine"], 5)
        self.assertEqual(len(results[0]["partialFingerprints"]["proofgateSha256"]), 64)


if __name__ == "__main__":
    unittest.main()
