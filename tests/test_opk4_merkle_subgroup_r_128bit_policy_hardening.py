# SPDX-License-Identifier: MIT
"""Regression tests for OP-K4 odd-batch Merkle subgroup-R, 128-bit bound, and policy flag hardening."""

from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import unittest
from pathlib import Path

from proofgate.opk4_merkle_hardened import (
    validate_128bit_weight as validate_128bit_weight_hardened,
    verify_subgroup_odd_scalar_batch_hardened,
)
from proofgate.rfc6962_olean_merkle import (
    _L,
    _BASE_POINT,
    _decode_point,
    _encode_point,
    _point_add,
    _scalar_mult,
    ed25519_public_key,
    ed25519_sign,
    validate_128bit_weight,
    verify_subgroup_odd_scalar_batch,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKER_JS = REPO_ROOT / "tools" / "cf_vaieg_v2_webcrypto_worker.js"
TRUST0_MJS = REPO_ROOT / "webcrypto_ed25519_merkle_trust0.mjs"


class _EvilInt(int):
    pass


def _make_valid_batch(count: int):
    items = []
    for idx in range(count):
        seed = hashlib.sha256(("opk4-clean-seed-" + str(idx)).encode("utf-8")).digest()
        pub = ed25519_public_key(seed)
        msg = ("opk4-clean-msg-" + str(idx)).encode("utf-8")
        sig = ed25519_sign(seed, msg)
        items.append((pub, msg, sig))
    return items


def _make_t2_forged_pair():
    seed = hashlib.sha256(b"opk4-t2-forged-seed").digest()
    pub = ed25519_public_key(seed)
    t2_bytes = bytes([0xEC]) + bytes([0xFF] * 30) + bytes([0x7F])
    t2_pt = _decode_point(t2_bytes)
    if t2_pt is None:
        raise RuntimeError("Failed to decode T2 torsion point")
    base_r_pt = _scalar_mult(7, _BASE_POINT)
    r_plus_t2 = _encode_point(_point_add(base_r_pt, t2_pt))
    msg1 = b"opk4-forged-msg-1"
    msg2 = b"opk4-forged-msg-2"
    h = hashlib.sha512(seed).digest()
    a_arr = bytearray(h[:32])
    a_arr[0] &= 248
    a_arr[31] &= 127
    a_arr[31] |= 64
    a_scalar = int.from_bytes(a_arr, "little")
    k1 = int.from_bytes(hashlib.sha512(r_plus_t2 + pub + msg1).digest(), "little") % _L
    k2 = int.from_bytes(hashlib.sha512(r_plus_t2 + pub + msg2).digest(), "little") % _L
    s1 = (7 + k1 * a_scalar) % _L
    s2 = (7 + k2 * a_scalar) % _L
    sig1 = r_plus_t2 + s1.to_bytes(32, "little")
    sig2 = r_plus_t2 + s2.to_bytes(32, "little")
    return [(pub, msg1, sig1), (pub, msg2, sig2)]


class TestOpk4MerkleSubgroupRAnd128BitPolicyHardening(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.valid_1 = _make_valid_batch(1)
        cls.valid_2 = _make_valid_batch(2)
        cls.valid_3 = _make_valid_batch(3)
        cls.forged_t2_pair = _make_t2_forged_pair()

    def test_empty_batch_rejected_fail_closed(self) -> None:
        self.assertFalse(verify_subgroup_odd_scalar_batch([]))
        res = verify_subgroup_odd_scalar_batch_hardened([])
        self.assertFalse(res.accepted)
        self.assertEqual(res.code, "EMPTY_BATCH_REJECTED")

    def test_t2_forged_pair_rejected_under_default_and_nonbool_flags(self) -> None:
        self.assertFalse(verify_subgroup_odd_scalar_batch(self.forged_t2_pair))
        self.assertTrue(
            verify_subgroup_odd_scalar_batch(
                self.forged_t2_pair,
                enforce_subgroup_r=False,
            )
        )
        for bad_flag in (0, None, "", [], 1, "false"):
            self.assertFalse(
                verify_subgroup_odd_scalar_batch(
                    self.forged_t2_pair,
                    enforce_subgroup_r=bad_flag,  # type: ignore[arg-type]
                )
            )
            res = verify_subgroup_odd_scalar_batch_hardened(
                self.forged_t2_pair,
                enforce_subgroup_r=bad_flag,  # type: ignore[arg-type]
            )
            self.assertFalse(res.accepted)
            self.assertEqual(res.code, "INVALID_POLICY_FLAG")

    def test_other_nonbool_policy_flags_rejected_on_clean_batch(self) -> None:
        for kw in (
            {"enforce_odd_weights": 0},
            {"enforce_subgroup_key": None},
            {"enforce_128bit_bound": 0},
            {"use_cofactor_8": 0},
            {"use_cofactor8": 0},
        ):
            self.assertFalse(verify_subgroup_odd_scalar_batch(self.valid_2, **kw))
        for kw in (
            {"enforce_odd_weights": 0},
            {"enforce_subgroup_key": None},
            {"enforce_128bit_bound": 0},
            {"use_cofactor_8": 0},
        ):
            res = verify_subgroup_odd_scalar_batch_hardened(self.valid_2, **kw)
            self.assertFalse(res.accepted)
            self.assertEqual(res.code, "INVALID_POLICY_FLAG")

    def test_evil_int_subclass_rejected_by_128bit_validator(self) -> None:
        evil = _EvilInt(1)
        self.assertEqual(validate_128bit_weight(evil, require_odd=True), (False, 0))
        self.assertEqual(validate_128bit_weight_hardened(evil, require_odd=True), (False, 0))
        self.assertFalse(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=[evil, 1],
                enforce_128bit_bound=True,
            )
        )
        self.assertFalse(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=[evil, 1],
                enforce_128bit_bound=False,
            )
        )
        res_h = verify_subgroup_odd_scalar_batch_hardened(
            self.valid_2,
            custom_weights=[evil, 1],
            enforce_128bit_bound=False,
        )
        self.assertFalse(res_h.accepted)
        self.assertEqual(res_h.code, "INVALID_WEIGHT")

    def test_128bit_bound_optout_no_uncaught_exception_and_rejects_nonpositive(self) -> None:
        big_weights = [(1 << 128) + 1, 3]
        self.assertFalse(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=big_weights,
                enforce_128bit_bound=True,
            )
        )
        self.assertTrue(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=big_weights,
                enforce_128bit_bound=False,
            )
        )
        self.assertFalse(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=[-3, 1],
                enforce_128bit_bound=False,
            )
        )
        self.assertFalse(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=[0, 1],
                enforce_128bit_bound=False,
            )
        )

    def test_clean_controls_accept_all(self) -> None:
        for batch in (self.valid_1, self.valid_2, self.valid_3):
            self.assertTrue(verify_subgroup_odd_scalar_batch(batch))
            res = verify_subgroup_odd_scalar_batch_hardened(batch)
            self.assertTrue(res.accepted)
            self.assertEqual(res.code, "OPK4_BATCH_VERIFIED")
        self.assertTrue(
            verify_subgroup_odd_scalar_batch(
                self.valid_2,
                custom_weights=[1, (1 << 128) - 1],
                enforce_128bit_bound=True,
            )
        )

    def test_webcrypto_js_worker_parity(self) -> None:
        payload = {
            "valid2": [
                {"pub32": p.hex(), "msg": m.hex(), "sig64": s.hex()}
                for p, m, s in self.valid_2
            ],
            "forged": [
                {"pub32": p.hex(), "msg": m.hex(), "sig64": s.hex()}
                for p, m, s in self.forged_t2_pair
            ],
        }
        js_script = r"""
const fs = require('fs');
const vm = require('vm');
const src = fs.readFileSync(process.argv[1], 'utf8').replace(/export\s+default\s+/g, 'globalThis.__defaultExport = ');
const wc = globalThis.crypto || require("crypto").webcrypto; const ctx = { console, Uint8Array, ArrayBuffer, DataView, TextEncoder, TextDecoder, BigInt, Map, Set, Array, Object, Number, String, Boolean, Error, TypeError, RangeError, crypto: wc }; ctx.globalThis = ctx;
vm.createContext(ctx);
vm.runInContext(src, ctx);
const data = JSON.parse(process.argv[2]);
function hexToU8(h) { return Uint8Array.from(Buffer.from(h, 'hex')); }
function dec(arr) { return arr.map(x => ({ pub32: hexToU8(x.pub32), msg: hexToU8(x.msg), sig64: hexToU8(x.sig64) })); }
(async () => {
  const valid2 = dec(data.valid2);
  const forged = dec(data.forged);
  const out = {
    empty: await ctx.verifySubgroupOddScalarBatch([]),
    forgedDefault: await ctx.verifySubgroupOddScalarBatch(forged),
    forgedNonBool0: await ctx.verifySubgroupOddScalarBatch(forged, { enforceSubgroupR: 0 }),
    forgedNonBoolNull: await ctx.verifySubgroupOddScalarBatch(forged, { enforceSubgroupR: null }),
    forgedNonBoolStr: await ctx.verifySubgroupOddScalarBatch(forged, { enforceSubgroupR: "false" }),
    forgedOptOutFalse: await ctx.verifySubgroupOddScalarBatch(forged, { enforceSubgroupR: false }),
    bigOptIn: await ctx.verifySubgroupOddScalarBatch(valid2, { customWeights: [(1n << 128n) + 1n, 3n], enforce128BitBound: true }),
    bigOptOut: await ctx.verifySubgroupOddScalarBatch(valid2, { customWeights: [(1n << 128n) + 1n, 3n], enforce128BitBound: false }),
    negOptOut: await ctx.verifySubgroupOddScalarBatch(valid2, { customWeights: [-3n, 1n], enforce128BitBound: false }),
    cleanValid2: await ctx.verifySubgroupOddScalarBatch(valid2),
  };
  console.log(JSON.stringify(out));
})().catch(e => { console.error(e); process.exit(2); });
"""
        proc = subprocess.run(
            ["node", "-e", js_script, str(WORKER_JS), json.dumps(payload)],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        res = json.loads(proc.stdout.strip())
        self.assertFalse(res["empty"])
        self.assertFalse(res["forgedDefault"])
        self.assertFalse(res["forgedNonBool0"])
        self.assertFalse(res["forgedNonBoolNull"])
        self.assertFalse(res["forgedNonBoolStr"])
        self.assertTrue(res["forgedOptOutFalse"])
        self.assertFalse(res["bigOptIn"])
        self.assertTrue(res["bigOptOut"])
        self.assertFalse(res["negOptOut"])
        self.assertTrue(res["cleanValid2"])

    def test_webcrypto_ed25519_merkle_trust0_mutations_and_clean_controls(self) -> None:
        mjs_probe = r"""
import { pathToFileURL } from 'node:url';
const m = await import(pathToFileURL(process.env.TRUST0_MJS).href);
const kp = await m.generateEd25519KeyPair();
const hashed = await Promise.all(m.LIVE_AGENT_METADATA.map(m.hashAgentMetadata));
const tree16 = await m.buildMerkleTree(hashed.map(h => h.leafDigest));
const sig16 = await m.signMerkleRoot(kp.keyPair.privateKey, tree16.root);
const p0 = m.getAuditPath(tree16, 0);

const mutations = [
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: tree16.root, auditPath: [], leafCount: tree16.leafCount }),
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: p0.map(s => ({ side: s.side === 'right' ? 'BOGUS' : s.side, sibling: s.sibling })), leafCount: tree16.leafCount }),
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: p0, leafCount: true }),
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: p0, leafCount: Infinity }),
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: null, leafCount: tree16.leafCount }),
  () => m.verifyTrustZeroAttestation({ publicKey: kp.keyPair.publicKey, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: [{ side: 'left', sibling: null }], leafCount: tree16.leafCount }),
  () => m.verifyTrustZeroAttestation({ publicKey: null, rootBytes: tree16.root, signature: sig16, leafDigest: hashed[0].leafDigest, auditPath: p0, leafCount: tree16.leafCount }),
  () => m.verifyTrustZeroAttestation(null),
];

let badAccept = 0;
let uncaught = 0;
for (const fn of mutations) {
  try {
    const ok = await fn();
    if (ok) badAccept += 1;
  } catch {
    uncaught += 1;
  }
}

let cleanAccept = 0;
for (const [n, leafIdx] of [[1, 0], [3, 2], [5, 4], [16, 0]]) {
  const t = await m.buildMerkleTree(hashed.slice(0, n).map(h => h.leafDigest));
  const s = await m.signMerkleRoot(kp.keyPair.privateKey, t.root);
  const ap = m.getAuditPath(t, leafIdx);
  const ok = await m.verifyTrustZeroAttestation({
    publicKey: kp.keyPair.publicKey,
    rootBytes: t.root,
    signature: s,
    leafDigest: hashed[leafIdx].leafDigest,
    auditPath: ap,
    leafCount: t.leafCount,
  });
  if (ok) cleanAccept += 1;
}
console.log(JSON.stringify({ badAccept, uncaught, cleanAccept }));
"""
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", mjs_probe], env={**os.environ, "TRUST0_MJS": str(TRUST0_MJS)},
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = json.loads(proc.stdout.strip())
        self.assertEqual(out["badAccept"], 0)
        self.assertEqual(out["uncaught"], 0)
        self.assertEqual(out["cleanAccept"], 4)

    def test_no_ast_assert_and_no_ascii36_in_hardened_files(self) -> None:
        for rel in (
            "proofgate/rfc6962_olean_merkle.py",
            "proofgate/opk4_merkle_hardened.py",
            "tests/test_opk4_merkle_subgroup_r_128bit_policy_hardening.py",
        ):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, msg=rel)
            tree = ast.parse(src)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], msg=rel)


if __name__ == "__main__":
    unittest.main()
