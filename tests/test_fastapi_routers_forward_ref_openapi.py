# SPDX-License-Identifier: MIT
"""Regression tests for PEP 563 FastAPI Request/Response forward-ref resolution across all 8 ProofGate routers."""
from __future__ import annotations

import importlib
import typing
import unittest
import warnings


ROUTER_SPECS = (
    ("proofgate.compass_g31_sarif_jcs_binder", "build_compass_g31_fastapi_router", 5),
    ("proofgate.g83_v20_reporeuse_v23_live_router", "build_g83_reporeuse_fastapi_router", 13),
    ("proofgate.g84_farkas_abcd_vas_router", "build_g84_farkas_abcd_vas_fastapi_router", 5),
    ("proofgate.g85_exposure_repair_router", "build_g85_fastapi_router", 5),
    ("proofgate.g90_g93_unified_asgi_registry", "build_unified_fastapi_router", 14),
    ("proofgate.g90_veratn_refactor_coi_router", "build_g90_fastapi_router", 5),
    ("proofgate.live_v260_trilogy6_parserdiff_unified_router", "build_v260_fastapi_router", 12),
    ("proofgate.live_v270_bartleby_specguard_unified_router", "build_v270_fastapi_router", 67),
)


class TestFastAPIRoutersForwardRefOpenAPI(unittest.TestCase):
    def test_01_all_8_routers_import_cleanly(self) -> None:
        for mod_name, builder_name, _ in ROUTER_SPECS:
            mod = importlib.import_module(mod_name)
            self.assertTrue(callable(getattr(mod, builder_name, None)), f"{mod_name}.{builder_name} missing")
            self.assertTrue(hasattr(mod, "Request"), f"{mod_name} missing module-level Request")
            self.assertTrue(hasattr(mod, "Response"), f"{mod_name} missing module-level Response")

    def test_02_all_8_routers_resolve_type_hints_and_openapi_when_fastapi_installed(self) -> None:
        try:
            from fastapi import FastAPI
        except ImportError:
            self.skipTest("fastapi not installed in this environment")
        for mod_name, builder_name, min_routes in ROUTER_SPECS:
            mod = importlib.import_module(mod_name)
            router = getattr(mod, builder_name)()
            self.assertIsNotNone(router, f"{mod_name}.{builder_name} returned None")
            self.assertGreaterEqual(len(router.routes), min_routes)
            for route in router.routes:
                ep = getattr(route, "endpoint", None)
                if ep is not None:
                    hints = typing.get_type_hints(ep)
                    self.assertIn("return", hints)
            app = FastAPI()
            app.include_router(router)
            with warnings.catch_warnings():
                warnings.filterwarnings("ignore", message="Duplicate Operation ID", category=UserWarning)
                schema = app.openapi()
            self.assertIn("paths", schema)
            self.assertGreater(len(schema["paths"]), 0)


if __name__ == "__main__":
    unittest.main()
