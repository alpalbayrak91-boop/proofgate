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



    def test_v23_reexports_clause_kind_finally_and_spans(self) -> None:
        from proofgate.ast_gate import (
            TRYSTAR_V23_VERSION,
            TryStarContextVarAuditorV23,
            audit_python_trystar_v23,
        )
        self.assertEqual(TRYSTAR_V23_VERSION, "2.3.0")
        self.assertIsNotNone(TryStarContextVarAuditorV23)
        src = """
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
try:
    raise ExceptionGroup("g", [ValueError()])
except* ValueError:
    ROLE.set("admin")
finally:
    _ = ROLE.get()
"""
        direct = audit_python_trystar_v23(src)
        self.assertEqual(direct["verdict"], "REJECT")
        self.assertEqual(direct["findings"][0]["clause_kind"], "finally")
        res = check_python_source(src)
        self.assertEqual(res.verdict, "REJECT")
        f0 = res.findings[0]
        self.assertEqual(f0["clause_kind"], "finally")
        self.assertIn("finally block", f0["message"])
        self.assertGreaterEqual(f0["end_line"], f0["line"])
        self.assertIn("end_col_offset_utf8", f0)

    def test_asyncio_run_not_misclassified_as_context_run(self) -> None:
        src = """
import asyncio
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
async def agen():
    tok = ROLE.set("admin")
    try:
        yield 1
    finally:
        ROLE.reset(tok)
async def main():
    try:
        raise ExceptionGroup("g", [ValueError(), TypeError()])
    except* ValueError:
        async for _ in agen():
            break
    except* TypeError:
        _ = ROLE.get()
asyncio.run(main())
"""
        res = check_python_source(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res.violations)

    def test_module_level_helper_and_alias_inherited_inside_function_def(self) -> None:
        src = """
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
ALIAS = ROLE
def helper():
    ALIAS.set("admin")
def entry():
    try:
        raise ExceptionGroup("g", [ValueError(), TypeError()])
    except* ValueError:
        helper()
    except* TypeError:
        _ = ROLE.get()
"""
        res = check_python_source(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res.violations)

    def test_shadowed_closing_and_aclosing_rejected(self) -> None:
        src_sync = """
from contextlib import nullcontext
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def closing(x):
    return nullcontext(x)
def gen():
    tok = ROLE.set("admin")
    try:
        yield 1
    finally:
        ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g:
        next(g)
except* TypeError:
    _ = ROLE.get()
"""
        res_sync = check_python_source(src_sync)
        self.assertEqual(res_sync.verdict, "REJECT")
        src_async = """
from contextlib import nullcontext as aclosing
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
async def agen():
    tok = ROLE.set("admin")
    try:
        yield 1
    finally:
        ROLE.reset(tok)
async def main():
    try:
        raise ExceptionGroup("g", [ValueError(), TypeError()])
    except* ValueError:
        async with aclosing(agen()) as g:
            await g.__anext__()
    except* TypeError:
        _ = ROLE.get()
"""
        res_async = check_python_source(src_async)
        self.assertEqual(res_async.verdict, "REJECT")

    def test_worktree_soundness_lean_spdx_and_hygiene(self) -> None:
        from pathlib import Path
        lean_file = Path(__file__).resolve().parents[1] / "formal" / "ProofGateTryStarCtxWorktreeSoundness.lean"
        self.assertTrue(lean_file.is_file())
        txt = lean_file.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", txt)
        self.assertNotIn(chr(36), txt)
        from proofgate.slsa_provenance import strip_lean4_nested_comments
        stripped = strip_lean4_nested_comments(txt)
        self.assertNotIn("native_decide", stripped)
        self.assertNotIn("sorry", stripped)

    def test_shadowed_closing_all_binding_forms_and_relative_import_rejected(self) -> None:
        vectors = {
            "class_def": """
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
class closing:
    def __init__(self, x): self.x = x
    def __enter__(self): return self.x
    def __exit__(self, *a): pass
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
            "ann_assign": """
from contextlib import nullcontext
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
closing: object = nullcontext
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
            "walrus": """
from contextlib import nullcontext
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    if (closing := nullcontext):
        with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
            "for_target": """
from contextlib import nullcontext
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    for closing in (nullcontext,):
        with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
            "tuple_unpack": """
from contextlib import nullcontext
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
closing, _ = nullcontext, 1
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
            "param_shadow": """
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
def run_with(closing):
    try:
        raise ExceptionGroup("g", [ValueError(), TypeError()])
    except* ValueError:
        with closing(gen()) as g: next(g)
    except* TypeError:
        _ = ROLE.get()
""",
            "relative_import": """
from .contextlib import closing
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
""",
        }
        for label, src in vectors.items():
            with self.subTest(vector=label):
                res = check_python_source(src)
                self.assertEqual(res.verdict, "REJECT")
                self.assertIn("REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK", res.violations)

        authentic = """
from contextlib import closing
from contextvars import ContextVar
ROLE = ContextVar("role", default="guest")
def gen():
    tok = ROLE.set("admin")
    try: yield 1
    finally: ROLE.reset(tok)
try:
    raise ExceptionGroup("g", [ValueError(), TypeError()])
except* ValueError:
    with closing(gen()) as g: next(g)
except* TypeError:
    _ = ROLE.get()
"""
        res_ok = check_python_source(authentic)
        self.assertEqual(res_ok.verdict, "ACCEPT")

if __name__ == "__main__":
    unittest.main()
