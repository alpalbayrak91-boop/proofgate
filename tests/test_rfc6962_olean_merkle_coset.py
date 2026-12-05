# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Comprehensive unit, cross-runtime parity, and Lean 4.36.0 kernel replay tests
for EYLEM-61419 / STRAT-4A356516DE coset symbols across:
  - proofgate/rfc6962_olean_merkle.py
  - tools/cf_vaieg_v2_webcrypto_worker.js
  - proofgate/rfc6962_olean_merkle_webcrypto.ts
  - formal/ProofGateRfc6962CosetOddBatchSoundness.lean
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from typing import Any

from proofgate import rfc6962_olean_merkle as m

_REPO_ROOT = Path(__file__).resolve().parent.parent
_WORKER_JS = _REPO_ROOT / "tools" / "cf_vaieg_v2_webcrypto_worker.js"
_WEBCRYPTO_TS = _REPO_ROOT / "proofgate" / "rfc6962_olean_merkle_webcrypto.ts"
_LEAN_SOUNDNESS = _REPO_ROOT / "formal" / "ProofGateRfc6962CosetOddBatchSoundness.lean"
_SELF_TEST = Path(__file__).resolve()


def _find_lean_bin(name: str) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    cand = Path.home() / ".elan" / "bin" / name
    if cand.is_file() and os.access(cand, os.X_OK):
        return str(cand)
    return None


def _run_node(js_code: str) -> Any:
    node_bin = shutil.which("node")
    assert node_bin is not None, "node binary required"
    proc = subprocess.run(
        [node_bin, "-e", js_code],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    if proc.returncode != 0:
        raise RuntimeError("Node execution failed: " + proc.stderr)
    return json.loads(proc.stdout)


class TestCosetSubgroupSymbolsAndParity(unittest.TestCase):
    def setUp(self) -> None:
        self.seed = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        self.pub0 = m.ed25519_public_key(self.seed)

    def test_public_curve_constants_and_crt_invariants(self) -> None:
        self.assertEqual(m.ED25519_P, (1 << 255) - 19)
        self.assertEqual(m.ED25519_L, (1 << 252) + 27742317777372353535851937790883648493)
        self.assertEqual(m.ED25519_COFACTOR, 8)
        self.assertEqual(m.ED25519_L_MOD_8, 5)
        self.assertEqual((m.ED25519_L_MOD_8 * m.ED25519_L_INV_MOD_8) % 8, 1)

    def test_zero_identity_and_torsion8_guards_py_and_js(self) -> None:
        zero_key = bytes(32)
        id_key = bytes([1]) + bytes(31)
        self.assertTrue(m.is_zero_or_identity_pubkey(zero_key))
        self.assertTrue(m.is_zero_or_identity_pubkey(id_key))
        self.assertFalse(m.is_zero_or_identity_pubkey(b""))
        self.assertFalse(m.is_zero_or_identity_pubkey(id_key + b"\xff"))

        for idx, t_hex in enumerate(m.ED25519_TORSION8_HEX):
            t_bytes = bytes.fromhex(t_hex)
            self.assertTrue(m.is_torsion8_pubkey(t_bytes))
            self.assertEqual(m.coset_torsion_index(t_bytes), idx)
            self.assertFalse(m.verify_prime_subgroup_key(t_bytes))
            dec = m.decompose_ed25519_coset(t_bytes)
            self.assertTrue(dec.valid_point)
            self.assertEqual(dec.coset_index, idx)
            self.assertEqual(dec.torsion_hex, t_hex)
            self.assertEqual(dec.prime_subgroup_hex, m.ED25519_TORSION8_HEX[0])
            self.assertFalse(dec.is_prime_subgroup)
            self.assertTrue(dec.is_torsion8)

        if shutil.which("node"):
            script = (
                "const w = require(" + json.dumps(str(_WORKER_JS)) + ");"
                "const out = {"
                "  nullGuard: w.isZeroOrIdentityPubkey(null),"
                "  len33Guard: w.isZeroOrIdentityPubkey(new Uint8Array([1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255])),"
                "  torsionFlags: w.ED25519_TORSION8_HEX.map(h => w.isTorsion8Pubkey(w.hexToBytes(h))),"
                "  torsionIdx: w.ED25519_TORSION8_HEX.map(h => w.cosetTorsionIndex(w.hexToBytes(h)))"
                "};"
                "process.stdout.write(JSON.stringify(out));"
            )
            js_res = _run_node(script)
            self.assertFalse(js_res["nullGuard"])
            self.assertFalse(js_res["len33Guard"])
            self.assertEqual(js_res["torsionFlags"], [True] * 8)
            self.assertEqual(js_res["torsionIdx"], list(range(8)))

    def test_all_8_cosets_crt_decomposition_and_projection_parity_py_and_js(self) -> None:
        a0_pt = m._decode_point_strict(self.pub0)
        assert a0_pt is not None
        coset_hexes: list[str] = []
        py_decomps: list[dict[str, Any]] = []
        for idx, t_hex in enumerate(m.ED25519_TORSION8_HEX):
            t_pt = m._decode_point_strict(bytes.fromhex(t_hex))
            assert t_pt is not None
            coset_bytes = m._encode_point(m._point_add(a0_pt, t_pt))
            coset_hexes.append(coset_bytes.hex())

            self.assertEqual(m.coset_torsion_index(coset_bytes), idx)
            self.assertEqual(m.extract_coset_torsion_point(coset_bytes), bytes.fromhex(t_hex))
            self.assertEqual(m.project_to_prime_subgroup(coset_bytes), self.pub0)
            dec = m.decompose_ed25519_coset(coset_bytes)
            self.assertTrue(dec.valid_point)
            self.assertEqual(dec.coset_index, idx)
            self.assertEqual(dec.torsion_hex, t_hex)
            self.assertEqual(dec.prime_subgroup_hex, self.pub0.hex())
            self.assertEqual(dec.is_prime_subgroup, idx == 0)
            self.assertFalse(dec.is_torsion8)
            py_decomps.append(dec.to_dict())

        bad_raw = bytes([0xFF]) * 32
        bad_dec = m.decompose_ed25519_coset(bad_raw)
        self.assertFalse(bad_dec.valid_point)
        self.assertIsNone(bad_dec.coset_index)

        if shutil.which("node"):
            script = (
                "const w = require(" + json.dumps(str(_WORKER_JS)) + ");"
                "const hexes = " + json.dumps(coset_hexes) + ";"
                "(async () => {"
                "  const jsDecomps = hexes.map(h => w.decomposeEd25519Coset(w.hexToBytes(h)));"
                "  const badDec = w.decomposeEd25519Coset(w.hexToBytes(" + json.dumps(bad_raw.hex()) + "));"
                "  const r0 = await w.fetch(new Request('https://vaieg.alplab.local/verify/coset', { method: 'POST', headers: {'content-type':'application/json'}, body: JSON.stringify({ pubkey_hex: hexes[0] }) }));"
                "  const r5 = await w.fetch(new Request('https://vaieg.alplab.local/verify/coset', { method: 'POST', headers: {'content-type':'application/json'}, body: JSON.stringify({ pubkey_hex: hexes[5] }) }));"
                "  process.stdout.write(JSON.stringify({"
                "    jsDecomps, badDec,"
                "    s0: r0.status, b0: JSON.parse(await r0.text()),"
                "    s5: r5.status, b5: JSON.parse(await r5.text())"
                "  }));"
                "})();"
            )
            js_res = _run_node(script)
            self.assertEqual(js_res["jsDecomps"], py_decomps)
            self.assertEqual(js_res["badDec"], bad_dec.to_dict())
            self.assertEqual(js_res["s0"], 200)
            self.assertTrue(js_res["b0"]["accepted"])
            self.assertEqual(js_res["b0"]["coset_index"], 0)
            self.assertEqual(js_res["s5"], 422)
            self.assertFalse(js_res["b5"]["accepted"])
            self.assertEqual(js_res["b5"]["coset_index"], 5)
            self.assertEqual(js_res["b5"]["prime_subgroup_hex"], self.pub0.hex())

    def test_js_tuple_batch_and_verify_sth_batch_parity(self) -> None:
        if not shutil.which("node"):
            return
        seed_a = hashlib.sha256(b"eylem-61419-sth-a").digest()
        seed_b = hashlib.sha256(b"eylem-61419-sth-b").digest()
        tree = m.RFC6962MerkleTree([b"olean-0", b"olean-1", b"olean-2"])
        sth_a = m.sign_tree_head(seed_a, tree, "t0", 1795970400000, 1795970400000)
        sth_b = m.sign_tree_head(seed_b, tree, "t1", 1795970460000, 1795970460000, sth_a.root_hash_hex)
        self.assertTrue(m.verify_sth_batch([sth_a, sth_b]))

        a_pt = m._decode_point_strict(bytes.fromhex(sth_b.public_key_hex))
        t2_pt = m._decode_point_strict(bytes.fromhex(m.ED25519_TORSION8_HEX[1]))
        assert a_pt is not None and t2_pt is not None
        coset_pub_hex = m._encode_point(m._point_add(a_pt, t2_pt)).hex()
        bad_sth_dict = dict(sth_b.to_dict())
        bad_sth_dict["public_key_hex"] = coset_pub_hex

        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS)) + ");"
            "const sthsGood = " + json.dumps([sth_a.to_dict(), sth_b.to_dict()]) + ";"
            "const sthsBad = " + json.dumps([sth_a.to_dict(), bad_sth_dict]) + ";"
            "(async () => {"
            "  const tupleItem = [w.hexToBytes(" + json.dumps(sth_a.public_key_hex) + "), w.hexToBytes(" + json.dumps(sth_a.message_bytes().hex()) + "), w.hexToBytes(" + json.dumps(sth_a.signature_hex) + ")];"
            "  const tupleOk = await w.verifySubgroupOddScalarBatch([tupleItem], { enforce_odd_weights: true, use_cofactor_8: false });"
            "  const goodOk = await w.verifySthBatch(sthsGood);"
            "  const badOk = await w.verifySthBatch(sthsBad);"
            "  process.stdout.write(JSON.stringify({ tupleOk, goodOk, badOk }));"
            "})();"
        )
        js_res = _run_node(script)
        self.assertTrue(js_res["tupleOk"])
        self.assertTrue(js_res["goodOk"])
        self.assertFalse(js_res["badOk"])

    def test_lean436_trust0_and_leanchecker_replay_if_available(self) -> None:
        self.assertTrue(_LEAN_SOUNDNESS.is_file())
        lean_bin = _find_lean_bin("lean")
        leanchecker_bin = _find_lean_bin("leanchecker")
        if not lean_bin:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            return
        with tempfile.TemporaryDirectory(prefix="pg_coset_lean_") as td:
            olean_out = Path(td) / "ProofGateRfc6962CosetOddBatchSoundness.olean"
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(_LEAN_SOUNDNESS)],
                capture_output=True,
                text=True,
                check=False,
                timeout=120,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertNotIn("sorryAx", proc.stdout + proc.stderr)
            self.assertNotIn("Lean.ofReduceBool", proc.stdout + proc.stderr)
            if leanchecker_bin:
                env = dict(os.environ)
                env["LEAN_PATH"] = td
                chk = subprocess.run(
                    [leanchecker_bin, "ProofGateRfc6962CosetOddBatchSoundness"],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=60,
                )
                self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)

    def test_kural3_spdx_and_unittest_hygiene(self) -> None:
        for p in (_REPO_ROOT / "proofgate" / "rfc6962_olean_merkle.py", _WORKER_JS, _WEBCRYPTO_TS, _LEAN_SOUNDNESS, _SELF_TEST):
            raw = p.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, f"chr(36) found in {p.name}")
            self.assertIn("SPDX-License-Identifier: MIT", raw)
        self.assertEqual(_WORKER_JS.read_text(encoding="utf-8").count(chr(96)), 0)
        tree = ast.parse(_SELF_TEST.read_text(encoding="utf-8"))
        orphans = [
            n.name
            for n in tree.body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test_")
        ]
        self.assertEqual(orphans, [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
