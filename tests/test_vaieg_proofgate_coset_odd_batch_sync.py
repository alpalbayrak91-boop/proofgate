#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Cross-runtime parity and adversarial test suite for OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71
integration into tools/cf_vaieg_v2_webcrypto_worker.js and proofgate/rfc6962_olean_merkle.py.

Covers:
  1. KURAL-3 hygiene (0 chr(36) everywhere, 0 backticks in JS worker, 0 orphan top-level tests).
  2. Live Node.js WebCrypto A0 + T2 coset-torsion consensus split reproduction & 0/100 closure.
  3. DEADEND-K4-COSET-MODL-PARITY-FLIP-AND-EVEN-Z-BATCH-20261201 ablation proof.
  4. All 8 E[8] torsion keys and all 7 A0 + T_k coset-torsion keys rejected in Python & JS.
  5. Odd-scalar 4-bit Pippenger MSM batch verification parity (Python <-> Node.js WebCrypto).
  6. StreamingDyadicFrontier exact root & 4,932-hash (101.2774x) parity at n=1..1000.
  7. Cloudflare Worker HTTP routes (/health, /verify/subgroup-key, /verify/batch, /verify/stream-root).
  8. ProofGate CHRONO-HYPERMEM SUBGROUP_KEY_REJECTED & verify_sth_batch checks.
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import pathlib
import subprocess
import unittest
from typing import Any

_ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
_WORKER_JS_PATH = _ROOT_DIR / "tools" / "cf_vaieg_v2_webcrypto_worker.js"
_MERKLE_PY_PATH = _ROOT_DIR / "proofgate" / "rfc6962_olean_merkle.py"
_TEST_PY_PATH = pathlib.Path(__file__).resolve()


def _load_rfc6962_module() -> Any:
    spec = importlib.util.spec_from_file_location("rfc6962_olean_merkle_direct", _MERKLE_PY_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    import sys
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


_PG = _load_rfc6962_module()


def _run_node_json(js_body: str) -> Any:
    proc = subprocess.run(
        ["node", "-e", js_body],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
        timeout=60,
    )
    if proc.returncode != 0:
        raise RuntimeError("Node failed: " + proc.stderr.decode("utf-8", errors="replace"))
    return json.loads(proc.stdout.decode("utf-8"))


def _build_coset_key_and_sigs(seed: bytes, torsion_idx: int, count: int) -> tuple[bytes, bytes, list[tuple[bytes, bytes]]]:
    """Construct A_coset = A0 + T_{torsion_idx} and signatures valid under RFC 8032 [8]-cofactor check."""
    digest = hashlib.sha512(seed).digest()
    a_scalar = _PG._clamp_scalar(digest[:32])
    prefix = digest[32:]
    a0_pt = _PG._scalar_mult(a_scalar, _PG._BASE_POINT)
    t_pt = _PG._decode_point(bytes.fromhex(_PG.ED25519_TORSION8_HEX[torsion_idx]))
    assert t_pt is not None
    a_coset_pt = _PG._point_add(a0_pt, t_pt)
    a_coset_bytes = _PG._encode_point(a_coset_pt)
    a0_bytes = _PG._encode_point(a0_pt)
    pairs: list[tuple[bytes, bytes]] = []
    for i in range(count):
        msg = ("coset-split-msg-" + str(i)).encode("ascii")
        r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % _PG._L
        r_enc = _PG._encode_point(_PG._scalar_mult(r, _PG._BASE_POINT))
        k = int.from_bytes(hashlib.sha512(r_enc + a_coset_bytes + msg).digest(), "little") % _PG._L
        s = (r + k * a_scalar) % _PG._L
        sig = r_enc + s.to_bytes(32, "little")
        pairs.append((msg, sig))
    return a0_bytes, a_coset_bytes, pairs


class TestKural3AndModuleHygiene(unittest.TestCase):
    def test_zero_chr36_across_all_files(self) -> None:
        for p in (_WORKER_JS_PATH, _MERKLE_PY_PATH, _TEST_PY_PATH):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, "chr(36) found in " + p.name)

    def test_worker_js_zero_backticks(self) -> None:
        txt = _WORKER_JS_PATH.read_text(encoding="utf-8")
        self.assertEqual(txt.count(chr(96)), 0)

    def test_zero_orphan_top_level_tests(self) -> None:
        tree = ast.parse(_TEST_PY_PATH.read_text(encoding="utf-8"))
        orphans = [
            n.name
            for n in tree.body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test_")
        ]
        self.assertEqual(orphans, [])


class TestCosetTorsionConsensusSplitClosure(unittest.TestCase):
    def setUp(self) -> None:
        self.seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        self.pub0 = _PG.ed25519_public_key(self.seed)

    def test_all_8_torsion_and_7_coset_keys_rejected_py_and_js(self) -> None:
        a0_pt = _PG._decode_point(self.pub0)
        assert a0_pt is not None
        candidate_hexes: list[tuple[str, bool]] = [(self.pub0.hex(), True)]
        for idx, t_hex in enumerate(_PG.ED25519_TORSION8_HEX):
            candidate_hexes.append((t_hex, False))
            if idx > 0:
                t_pt = _PG._decode_point(bytes.fromhex(t_hex))
                assert t_pt is not None
                coset_hex = _PG._encode_point(_PG._point_add(a0_pt, t_pt)).hex()
                candidate_hexes.append((coset_hex, False))

        for h, expected in candidate_hexes:
            self.assertEqual(_PG.verify_prime_subgroup_key(bytes.fromhex(h)), expected, h)

        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "const cands = " + json.dumps([h for h, _ in candidate_hexes]) + ";"
            "const out = cands.map(h => w.verifyPrimeSubgroupKey(w.hexToBytes(h)));"
            "process.stdout.write(JSON.stringify(out));"
        )
        js_out = _run_node_json(script)
        self.assertEqual(js_out, [exp for _, exp in candidate_hexes])

    def test_a0_plus_t2_live_webcrypto_split_and_0_of_100_closure(self) -> None:
        # Torsion index 1 is T2 (order 2: ecff...7f)
        a0_bytes, a_coset_bytes, pairs = _build_coset_key_and_sigs(self.seed, torsion_idx=1, count=100)
        self.assertTrue(_PG.verify_prime_subgroup_key(a0_bytes))
        self.assertFalse(_PG.verify_prime_subgroup_key(a_coset_bytes))
        self.assertNotIn(a_coset_bytes.hex(), _PG.ED25519_TORSION8_HEX)

        # 1. RFC 8032 [8]-cofactored batch accepts 100/100 coset-torsion signatures
        py_cofactor8_accept = sum(
            1
            for msg, sig in pairs
            if _PG.verify_subgroup_odd_scalar_batch(
                [(a_coset_bytes, msg, sig)],
                enforce_subgroup_key=False,
                use_cofactor_8=True,
            )
        )
        self.assertEqual(py_cofactor8_accept, 100)

        # 2. ProofGate Python guarded single + batch reject 100/100 (0/100 accepted)
        py_guarded_single = sum(
            1 for msg, sig in pairs if _PG.ed25519_verify(a_coset_bytes, msg, sig)
        )
        py_guarded_batch = sum(
            1 for msg, sig in pairs if _PG.verify_subgroup_odd_scalar_batch([(a_coset_bytes, msg, sig)])
        )
        self.assertEqual(py_guarded_single, 0)
        self.assertEqual(py_guarded_batch, 0)

        # 3. DEADEND ablation: odd weights WITHOUT [L]A==O still leaks coset keys when (z*k) mod L is even
        py_odd_without_subgroup = sum(
            1
            for msg, sig in pairs
            if _PG.verify_subgroup_odd_scalar_batch(
                [(a_coset_bytes, msg, sig)],
                enforce_odd_weights=True,
                enforce_subgroup_key=False,
                use_cofactor_8=False,
            )
        )
        self.assertGreater(py_odd_without_subgroup, 20)
        self.assertLess(py_odd_without_subgroup, 80)

        # 4. Live Node.js WebCrypto raw subtle.verify vs guarded worker (ed25519VerifyStrict + batch)
        payload = {
            "pub_hex": a_coset_bytes.hex(),
            "pairs": [{"msg_hex": m.hex(), "sig_hex": s.hex()} for m, s in pairs],
        }
        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "const data = " + json.dumps(payload) + ";"
            "(async () => {"
            "  const pub = w.hexToBytes(data.pub_hex);"
            "  const key = await globalThis.crypto.subtle.importKey('raw', pub, { name: 'Ed25519' }, false, ['verify']);"
            "  let rawAccepted = 0;"
            "  let guardedSingleAccepted = 0;"
            "  let guardedBatchAccepted = 0;"
            "  const batchItems = [];"
            "  for (let i = 0; i < data.pairs.length; i += 1) {"
            "    const msg = w.hexToBytes(data.pairs[i].msg_hex);"
            "    const sig = w.hexToBytes(data.pairs[i].sig_hex);"
            "    if (await globalThis.crypto.subtle.verify({ name: 'Ed25519' }, key, sig, msg)) rawAccepted += 1;"
            "    if (await w.ed25519VerifyStrict(pub, msg, sig)) guardedSingleAccepted += 1;"
            "    const item = { pub32: pub, msg: msg, sig64: sig };"
            "    batchItems.push(item);"
            "    if (await w.verifySubgroupOddScalarBatch([item])) guardedBatchAccepted += 1;"
            "  }"
            "  const fullBatchOk = await w.verifySubgroupOddScalarBatch(batchItems);"
            "  process.stdout.write(JSON.stringify({ rawAccepted, guardedSingleAccepted, guardedBatchAccepted, fullBatchOk }));"
            "})();"
        )
        js_res = _run_node_json(script)
        self.assertGreater(js_res["rawAccepted"], 25)
        self.assertLess(js_res["rawAccepted"], 75)
        self.assertEqual(js_res["guardedSingleAccepted"], 0)
        self.assertEqual(js_res["guardedBatchAccepted"], 0)
        self.assertFalse(js_res["fullBatchOk"])

    def test_even_weight_forged_r_torsion_deadend_vs_odd_weight_rejection(self) -> None:
        # Forge R' = R + T2 on a valid prime-subgroup key: even z=2 cancels T2, odd z|=1 catches it!
        msg = b"deadend-even-z-r-torsion"
        sig = _PG.ed25519_sign(self.seed, msg)
        r_pt = _PG._decode_point(sig[:32])
        t2_pt = _PG._decode_point(bytes.fromhex(_PG.ED25519_TORSION8_HEX[1]))
        assert r_pt is not None and t2_pt is not None
        # Construct valid signature for R' with same k? No: construct fake R'=R+T2 where s*B = R + k*A
        # Under even weight z=2: 2*s*B == 2*(R+T2) + 2*k*A = 2*R + 2*k*A holds if k uses R'! Wait:
        # k depends on R_bytes, so we sign with r' and add T2 to R only in equation:
        # Better: forge s' = (r + k'*a) mod L using R' = [r]B + T2 in hash k' = H(R' || A || msg)!
        digest = hashlib.sha512(self.seed).digest()
        a_scalar = _PG._clamp_scalar(digest[:32])
        r = int.from_bytes(hashlib.sha512(digest[32:] + msg).digest(), "little") % _PG._L
        r_prime_bytes = _PG._encode_point(_PG._point_add(_PG._scalar_mult(r, _PG._BASE_POINT), t2_pt))
        k_prime = int.from_bytes(hashlib.sha512(r_prime_bytes + self.pub0 + msg).digest(), "little") % _PG._L
        s_prime = (r + k_prime * a_scalar) % _PG._L
        forged_sig = r_prime_bytes + s_prime.to_bytes(32, "little")

        # Single cofactorless check rejects it (R' = [r]B + T2 != [r]B)
        self.assertFalse(_PG.ed25519_verify(self.pub0, msg, forged_sig))
        # Legacy mode (enforce_subgroup_r=False) with even weight z=2 erroneously ACCEPTS because 2*T2 = O!
        self.assertTrue(
            _PG.verify_subgroup_odd_scalar_batch(
                [(self.pub0, msg, forged_sig)],
                custom_weights=[2],
                enforce_odd_weights=False,
                enforce_subgroup_key=True,
                enforce_subgroup_r=False,
            )
        )
        # Default OP-K4 V73 fail-closed mode (enforce_subgroup_r=True) REJECTS even with z=2!
        self.assertFalse(
            _PG.verify_subgroup_odd_scalar_batch(
                [(self.pub0, msg, forged_sig)],
                custom_weights=[2],
                enforce_odd_weights=False,
                enforce_subgroup_key=True,
            )
        )
        # Odd batch weight (z |= 1) REJECTS it in both Python and JS!
        self.assertFalse(
            _PG.verify_subgroup_odd_scalar_batch(
                [(self.pub0, msg, forged_sig)],
                custom_weights=[2],
                enforce_odd_weights=True,
                enforce_subgroup_key=True,
            )
        )
        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "(async () => {"
            "  const item = { pub32: w.hexToBytes(" + json.dumps(self.pub0.hex()) + "), msg: w.hexToBytes(" + json.dumps(msg.hex()) + "), sig64: w.hexToBytes(" + json.dumps(forged_sig.hex()) + ") };"
            "  const evenLegacyOk = await w.verifySubgroupOddScalarBatch([item], { customWeights: [2], enforceOddWeights: false, enforceSubgroupR: false });"
            "  const evenDefaultOk = await w.verifySubgroupOddScalarBatch([item], { customWeights: [2], enforceOddWeights: false });"
            "  const oddOk = await w.verifySubgroupOddScalarBatch([item], { customWeights: [2], enforceOddWeights: true });"
            "  process.stdout.write(JSON.stringify({ evenLegacyOk, evenDefaultOk, oddOk }));"
            "})();"
        )
        js_res = _run_node_json(script)
        self.assertTrue(js_res["evenLegacyOk"])
        self.assertFalse(js_res["evenDefaultOk"])
        self.assertFalse(js_res["oddOk"])


class TestOddScalarPippengerBatchAndStreamingFrontierParity(unittest.TestCase):
    def test_valid_and_forged_multikey_batch_parity_py_and_js(self) -> None:
        seeds = [hashlib.sha256(("batch-seed-" + str(i)).encode("ascii")).digest() for i in range(4)]
        pubs = [_PG.ed25519_public_key(s) for s in seeds]
        items: list[tuple[bytes, bytes, bytes]] = []
        for i in range(16):
            idx = i % len(seeds)
            msg = ("pippenger-batch-msg-" + str(i)).encode("ascii")
            sig = _PG.ed25519_sign(seeds[idx], msg)
            items.append((pubs[idx], msg, sig))

        self.assertTrue(_PG.verify_subgroup_odd_scalar_batch(items))

        # Tamper 1 bit in item 11
        bad_items = list(items)
        b_sig = bytearray(bad_items[11][2])
        b_sig[17] ^= 0x04
        bad_items[11] = (bad_items[11][0], bad_items[11][1], bytes(b_sig))
        self.assertFalse(_PG.verify_subgroup_odd_scalar_batch(bad_items))

        # Cross-runtime JS WebCrypto parity via evaluateVector('batch_ed25519')
        def _to_vec(vid: int, lst: list[tuple[bytes, bytes, bytes]]) -> dict[str, Any]:
            return {
                "id": vid,
                "kind": "batch_ed25519",
                "items": [
                    {"pubkey_hex": p.hex(), "message_hex": m.hex(), "signature_hex": s.hex()}
                    for p, m, s in lst
                ],
            }

        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "const vGood = " + json.dumps(_to_vec(1, items)) + ";"
            "const vBad = " + json.dumps(_to_vec(2, bad_items)) + ";"
            "(async () => {"
            "  const rGood = await w.evaluateVector(vGood);"
            "  const rBad = await w.evaluateVector(vBad);"
            "  process.stdout.write(JSON.stringify({ rGood, rBad }));"
            "})();"
        )
        js_res = _run_node_json(script)
        self.assertTrue(js_res["rGood"]["accepted"])
        self.assertEqual(js_res["rGood"]["count"], 16)
        self.assertFalse(js_res["rBad"]["accepted"])

    def test_streaming_dyadic_frontier_1000_leaves_exact_parity_py_and_js(self) -> None:
        payloads = [("stream-leaf-" + str(i)).encode("ascii") for i in range(1000)]
        frontier = _PG.StreamingDyadicFrontier()
        checkpoints = {1, 2, 3, 4, 7, 8, 15, 16, 31, 63, 128, 255, 512, 1000}
        for t, payload in enumerate(payloads, 1):
            root, perm_step, ephem_step = frontier.append_leaf_payload(payload)
            # Exact popcount(t-1) identity at every step
            self.assertEqual(perm_step + ephem_step, (t - 1).bit_count())
            if t in checkpoints:
                full_tree = _PG.RFC6962MerkleTree(payloads[:t])
                self.assertEqual(root, full_tree.root)

        self.assertEqual(frontier.size, 1000)
        self.assertEqual(frontier.permanent_hashes, 994)
        self.assertEqual(frontier.ephemeral_fold_hashes, 3938)
        self.assertEqual(frontier.permanent_hashes + frontier.ephemeral_fold_hashes, 4932)

        # Cross-runtime JS StreamingDyadicFrontier parity at n=1000
        vec = {
            "id": 99,
            "kind": "stream_merkle",
            "leaves_hex": [p.hex() for p in payloads],
            "expected_root_hex": frontier.root_hex,
        }
        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "const vec = " + json.dumps(vec) + ";"
            "(async () => {"
            "  const res = await w.evaluateVector(vec);"
            "  process.stdout.write(JSON.stringify(res));"
            "})();"
        )
        js_res = _run_node_json(script)
        self.assertTrue(js_res["accepted"])
        self.assertEqual(js_res["root_hex"], frontier.root_hex)
        self.assertEqual(js_res["permanent_hashes"], 994)
        self.assertEqual(js_res["ephemeral_fold_hashes"], 3938)
        self.assertEqual(js_res["total_internal_hashes"], 4932)


class TestProofGateChronoAndWorkerHttpRoutes(unittest.TestCase):
    def test_chrono_hypermem_rejects_coset_torsion_sth_key_and_sth_batch(self) -> None:
        seed_t0 = hashlib.sha256(b"chrono-t0-subgroup-test").digest()
        seed_t1 = hashlib.sha256(b"chrono-t1-subgroup-test").digest()
        payloads = [hashlib.sha256(("thm-" + str(i)).encode("ascii")).digest() for i in range(8)]
        tree = _PG.RFC6962MerkleTree(payloads)
        sth_t0 = _PG.sign_tree_head(seed_t0, tree, "t0_gen", 1795970400000, 1795970400000)
        sth_t1 = _PG.sign_tree_head(
            seed_t1, tree, "t1_ver", 1795970460000, 1795970460000, anchor_t0_root_hex=sth_t0.root_hash_hex
        )
        self.assertTrue(_PG.verify_sth_batch([sth_t0, sth_t1]))
        res_ok = _PG.verify_chrono_hypermem_cross_check(sth_t0, sth_t1, sth_t0.root_hash_hex, [])
        self.assertTrue(res_ok.accepted)
        self.assertTrue(res_ok.checks["subgroup_keys_valid"])

        # Replace t1 public key with A1 + T2 coset-torsion key
        _, a1_coset, _ = _build_coset_key_and_sigs(seed_t1, torsion_idx=1, count=1)
        bad_sth_t1 = _PG.SignedTreeHead(
            epoch_label=sth_t1.epoch_label,
            tree_size=sth_t1.tree_size,
            tx_time_ms=sth_t1.tx_time_ms,
            valid_time_ms=sth_t1.valid_time_ms,
            root_hash_hex=sth_t1.root_hash_hex,
            public_key_hex=a1_coset.hex(),
            signature_hex=sth_t1.signature_hex,
            anchor_t0_root_hex=sth_t1.anchor_t0_root_hex,
        )
        res_bad = _PG.verify_chrono_hypermem_cross_check(sth_t0, bad_sth_t1, sth_t0.root_hash_hex, [])
        self.assertFalse(res_bad.accepted)
        self.assertEqual(res_bad.code, "SUBGROUP_KEY_REJECTED")
        self.assertFalse(_PG.verify_sth_batch([sth_t0, bad_sth_t1]))

    def test_worker_http_new_guard_routes(self) -> None:
        seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        pub0, pub_coset, _ = _build_coset_key_and_sigs(seed, torsion_idx=1, count=1)
        msg = b"http-batch-route-check"
        sig = _PG.ed25519_sign(seed, msg)
        leaves = [b"l0", b"l1", b"l2", b"l3", b"l4"]
        expected_root = _PG.RFC6962MerkleTree(leaves).root_hex

        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "async function call(method, path, body) {"
            "  const opts = { method };"
            "  if (body !== undefined) { opts.body = JSON.stringify(body); opts.headers = {'content-type':'application/json'}; }"
            "  const r = await w.fetch(new Request('https://vaieg.alplab.local' + path, opts));"
            "  return { status: r.status, body: JSON.parse(await r.text()) };"
            "}"
            "(async () => {"
            "  const health = await call('GET', '/health');"
            "  const skOk = await call('POST', '/verify/subgroup-key', { pubkey_hex: " + json.dumps(pub0.hex()) + " });"
            "  const skBad = await call('POST', '/verify/subgroup-key', { pubkey_hex: " + json.dumps(pub_coset.hex()) + " });"
            "  const batchOk = await call('POST', '/verify/batch', { items: [{ pubkey_hex: " + json.dumps(pub0.hex()) + ", message_hex: " + json.dumps(msg.hex()) + ", signature_hex: " + json.dumps(sig.hex()) + " }] });"
            "  const streamOk = await call('POST', '/verify/stream-root', { leaves_hex: " + json.dumps([b.hex() for b in leaves]) + ", expected_root_hex: " + json.dumps(expected_root) + " });"
            "  process.stdout.write(JSON.stringify({ health, skOk, skBad, batchOk, streamOk }));"
            "})();"
        )
        res = _run_node_json(script)
        self.assertEqual(res["health"]["status"], 200)
        self.assertEqual(res["health"]["body"]["guard"], "OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71")
        self.assertEqual(res["skOk"]["status"], 200)
        self.assertTrue(res["skOk"]["body"]["accepted"])
        self.assertEqual(res["skBad"]["status"], 422)
        self.assertFalse(res["skBad"]["body"]["accepted"])
        self.assertEqual(res["batchOk"]["status"], 200)
        self.assertTrue(res["batchOk"]["body"]["accepted"])
        self.assertEqual(res["streamOk"]["status"], 200)
        self.assertTrue(res["streamOk"]["body"]["accepted"])
        self.assertEqual(res["streamOk"]["body"]["root_hex"], expected_root)


    def test_fiat_shamir_transcript_binding_and_s_swap_rejection_py_and_js(self) -> None:
        seed0 = hashlib.sha256(b"fs-transcript-seed-0").digest()
        seed1 = hashlib.sha256(b"fs-transcript-seed-1").digest()
        pub0 = _PG.ed25519_public_key(seed0)
        pub1 = _PG.ed25519_public_key(seed1)
        msg0 = b"fs-transcript-msg-0"
        msg1 = b"fs-transcript-msg-1"
        sig0 = _PG.ed25519_sign(seed0, msg0)
        sig1 = _PG.ed25519_sign(seed1, msg1)

        items_tuple = [(pub0, msg0, sig0), (pub1, msg1, sig1)]
        items_dict = [
            {"pub32": pub0, "msg": msg0, "sig64": sig0},
            {"pub32": pub1, "msg": msg1, "sig64": sig1},
        ]
        self.assertTrue(_PG.verify_subgroup_odd_scalar_batch(items_tuple))
        self.assertTrue(_PG.verify_subgroup_odd_scalar_batch(items_dict))

        td_orig = _PG.compute_batch_transcript_digest(items_tuple)
        z0_orig = _PG.derive_fiat_shamir_odd_weight(td_orig, 0, sig0[:32], sig0[32:], pub0, msg0)
        z1_orig = _PG.derive_fiat_shamir_odd_weight(td_orig, 1, sig1[:32], sig1[32:], pub1, msg1)
        self.assertEqual(z0_orig & 1, 1)
        self.assertEqual(z1_orig & 1, 1)

        # Mutating msg1 or s1 while keeping (R_0, A_0, R_1, A_1) fixed must change BOTH transcript and weights
        items_msg_mut = [(pub0, msg0, sig0), (pub1, b"fs-transcript-msg-1-mut", sig1)]
        td_msg_mut = _PG.compute_batch_transcript_digest(items_msg_mut)
        self.assertNotEqual(td_orig, td_msg_mut)
        z0_msg_mut = _PG.derive_fiat_shamir_odd_weight(td_msg_mut, 0, sig0[:32], sig0[32:], pub0, msg0)
        self.assertNotEqual(z0_orig, z0_msg_mut)

        # Cross-item s-swap attack: keep (R_0, A_0) and (R_1, A_1) intact, swap s_0 and s_1
        swapped_sig0 = sig0[:32] + sig1[32:]
        swapped_sig1 = sig1[:32] + sig0[32:]
        items_s_swap = [(pub0, msg0, swapped_sig0), (pub1, msg1, swapped_sig1)]
        td_s_swap = _PG.compute_batch_transcript_digest(items_s_swap)
        self.assertNotEqual(td_orig, td_s_swap)
        z0_s_swap = _PG.derive_fiat_shamir_odd_weight(td_s_swap, 0, swapped_sig0[:32], swapped_sig0[32:], pub0, msg0)
        self.assertNotEqual(z0_orig, z0_s_swap)
        self.assertFalse(_PG.verify_subgroup_odd_scalar_batch(items_s_swap))

        # Verify bit-exact transcript digest & weight parity with Node.js WebCrypto worker
        script = (
            "const w = require(" + json.dumps(str(_WORKER_JS_PATH)) + ");"
            "(async () => {"
            "  const items = ["
            "    { pub32: w.hexToBytes(" + json.dumps(pub0.hex()) + "), msg: w.hexToBytes(" + json.dumps(msg0.hex()) + "), sig64: w.hexToBytes(" + json.dumps(sig0.hex()) + ") },"
            "    { pub32: w.hexToBytes(" + json.dumps(pub1.hex()) + "), msg: w.hexToBytes(" + json.dumps(msg1.hex()) + "), sig64: w.hexToBytes(" + json.dumps(sig1.hex()) + ") }"
            "  ];"
            "  const swapItems = ["
            "    { pub32: w.hexToBytes(" + json.dumps(pub0.hex()) + "), msg: w.hexToBytes(" + json.dumps(msg0.hex()) + "), sig64: w.hexToBytes(" + json.dumps(swapped_sig0.hex()) + ") },"
            "    { pub32: w.hexToBytes(" + json.dumps(pub1.hex()) + "), msg: w.hexToBytes(" + json.dumps(msg1.hex()) + "), sig64: w.hexToBytes(" + json.dumps(swapped_sig1.hex()) + ") }"
            "  ];"
            "  const td = await w.computeBatchTranscriptDigest(items);"
            "  const z0 = await w.deriveFiatShamirOddWeight(td, 0, items[0].sig64.subarray(0,32), items[0].sig64.subarray(32,64), items[0].pub32, items[0].msg, true);"
            "  const z1 = await w.deriveFiatShamirOddWeight(td, 1, items[1].sig64.subarray(0,32), items[1].sig64.subarray(32,64), items[1].pub32, items[1].msg, true);"
            "  const okOrig = await w.verifySubgroupOddScalarBatch(items);"
            "  const okSwap = await w.verifySubgroupOddScalarBatch(swapItems);"
            "  process.stdout.write(JSON.stringify({ tdHex: w.bytesToHex(td), z0: z0.toString(), z1: z1.toString(), okOrig, okSwap }));"
            "})();"
        )
        js_res = _run_node_json(script)
        self.assertEqual(js_res["tdHex"], td_orig.hex())
        self.assertEqual(int(js_res["z0"]), z0_orig)
        self.assertEqual(int(js_res["z1"]), z1_orig)
        self.assertTrue(js_res["okOrig"])
        self.assertFalse(js_res["okSwap"])

    def test_strict_symbol_aliases_parity(self) -> None:
        zero_key = bytes(32)
        id_key = bytes([1]) + bytes(31)
        self.assertTrue(_PG.is_zero_or_identity_pubkey(zero_key))
        self.assertTrue(_PG.is_zero_or_identity_pubkey(id_key))
        seed = hashlib.sha256(b"strict-alias-seed").digest()
        pub = _PG.ed25519_public_key(seed)
        msg = b"strict-alias-msg"
        sig = _PG.ed25519_sign(seed, msg)
        self.assertFalse(_PG.is_zero_or_identity_pubkey(pub))
        self.assertIsNotNone(_PG._decode_point_strict(pub))
        self.assertTrue(_PG.ed25519_verify_strict(pub, msg, sig))
        self.assertTrue(
            _PG.verify_subgroup_odd_scalar_batch(
                [{"pub32": pub, "msg": msg, "sig64": sig}],
                use_cofactor8=False,
            )
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
