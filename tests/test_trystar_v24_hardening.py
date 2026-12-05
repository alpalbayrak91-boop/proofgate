# SPDX-License-Identifier: MIT
"""Tests for TryStar ContextVar v2.4.0 hardening (partialmethod, ExitStack.callback, import aliases, while/match walrus)."""
from __future__ import annotations

import ast
import unittest

from proofgate.trystar_contextvar_gate import audit_python_trystar_v23


@unittest.skipUnless(hasattr(ast, "TryStar"), "PEP 654 ast.TryStar requires Python 3.11+")
class TestTryStarV24Hardening(unittest.TestCase):
    def test_exitstack_callback_leak_rejected(self) -> None:
        src = (
            "from contextlib import ExitStack\n"
            "from contextvars import ContextVar\n"
            "var = ContextVar('x', default=0)\n"
            "def f():\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        with ExitStack() as st:\n"
            "            st.callback(lambda: var.set(1))\n"
            "    except* KeyError:\n"
            "        y = var.get()\n"
        )
        res = audit_python_trystar_v23(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["violation_count"], 1)

    def test_exitstack_clean_callback_accepted(self) -> None:
        src = (
            "from contextlib import ExitStack\n"
            "from contextvars import ContextVar\n"
            "var = ContextVar('x', default=0)\n"
            "def f():\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        with ExitStack() as st:\n"
            "            st.callback(lambda: 42)\n"
            "    except* KeyError:\n"
            "        y = var.get()\n"
        )
        res = audit_python_trystar_v23(src)
        self.assertEqual(res["verdict"], "ACCEPT")

    def test_partialmethod_function_and_lambda_rejected(self) -> None:
        src_fn = (
            "from contextvars import ContextVar\n"
            "from functools import partialmethod\n"
            "var = ContextVar('x', default=0)\n"
            "class C:\n"
            "    def setter(self):\n"
            "        var.set(1)\n"
            "    run_leak = partialmethod(setter)\n"
            "    def f(self):\n"
            "        try:\n"
            "            step()\n"
            "        except* ValueError:\n"
            "            self.run_leak()\n"
            "        except* KeyError:\n"
            "            y = var.get()\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_fn)["verdict"], "REJECT")

        src_lam = (
            "from contextvars import ContextVar\n"
            "from functools import partialmethod\n"
            "var = ContextVar('x', default=0)\n"
            "class C:\n"
            "    run_leak = partialmethod(lambda self: var.set(1))\n"
            "    def f(self):\n"
            "        try:\n"
            "            step()\n"
            "        except* ValueError:\n"
            "            self.run_leak()\n"
            "        except* KeyError:\n"
            "            y = var.get()\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_lam)["verdict"], "REJECT")

    def test_import_aliases_for_functools_and_copy_context(self) -> None:
        src_ft = (
            "from contextvars import ContextVar\n"
            "import functools as ft\n"
            "var = ContextVar('x', default=0)\n"
            "def setter():\n"
            "    var.set(1)\n"
            "run_leak = ft.partial(setter)\n"
            "def f():\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        run_leak()\n"
            "    except* KeyError:\n"
            "        y = var.get()\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_ft)["verdict"], "REJECT")

        src_cc_shared = (
            "from contextvars import ContextVar as CV, copy_context as cc\n"
            "var = CV('x', default=0)\n"
            "def f():\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        ctx = cc()\n"
            "        ctx.run(lambda: var.set(1))\n"
            "    except* KeyError:\n"
            "        ctx.run(lambda: var.get())\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_cc_shared)["verdict"], "REJECT")

        src_cc_clean = (
            "from contextvars import ContextVar as CV, copy_context as cc\n"
            "var = CV('x', default=0)\n"
            "def f():\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        cc().run(lambda: var.set(1))\n"
            "    except* KeyError:\n"
            "        cc().run(lambda: var.get())\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_cc_clean)["verdict"], "ACCEPT")

    def test_while_and_match_walrus_copy_context(self) -> None:
        src_while_clean = (
            "from contextvars import ContextVar, copy_context\n"
            "var = ContextVar('x', default=0)\n"
            "def f(cond):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        while (c := copy_context()) and cond():\n"
            "            c.run(lambda: var.set(1))\n"
            "    except* KeyError:\n"
            "        y = var.get()\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_while_clean)["verdict"], "ACCEPT")

        src_match_leak = (
            "from contextvars import ContextVar, copy_context\n"
            "var = ContextVar('x', default=0)\n"
            "def f(x):\n"
            "    try:\n"
            "        step()\n"
            "    except* ValueError:\n"
            "        match x:\n"
            "            case _ if (c := copy_context()):\n"
            "                c.run(lambda: var.set(1))\n"
            "    except* TypeError:\n"
            "        c.run(lambda: var.get())\n"
        )
        self.assertEqual(audit_python_trystar_v23(src_match_leak)["verdict"], "REJECT")


if __name__ == "__main__":
    unittest.main()
