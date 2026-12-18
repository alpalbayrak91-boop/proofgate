# SPDX-License-Identifier: MIT
"""Regression tests for OP-K4 odd-batch Merkle WebCrypto/Python parity:
2-signature torsion cancellation (enforce_subgroup_r), s-cancellation forgery,
and strict 128-bit weight bounds [1, 2^128 - 1] in pippengerMsm128 and batch verify."""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import shutil
import subprocess
import unittest

from proofgate.rfc6962_olean_merkle import (
    _BASE_POINT,
    _L,
    _P,
    _decode_point,
    _encode_point,
    _point_add,
    _scalar_mult,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify_strict,
    pippenger_msm_128,
    verify_subgroup_odd_scalar_batch,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKER_JS = REPO_ROOT / "tools" / "cf_vaieg_v2_webcrypto_worker.js"
NODE_BIN = shutil.which("node")

# Order-2 torsion point T_2 = (0, -1 mod P) on Ed25519: 2*T_2 == O, L*T_2 == T_2 != O.
_T2_BYTES = _encode_point((0, _P - 1, 1, 0))
_T2_PT = _decode_point(_T2_BYTES)


def _make_forged_torsion_pair() -> list[tuple[bytes, bytes, bytes]]:
    """Construct two individually INVALID signatures whose R_i' = R_i + T_2 torsion
    cancels in a 2-signature odd-weight batch because z_0 + z_1 is even."""
    items: list[tuple[bytes, bytes, bytes]] = []
    for idx in range(2):
        seed = hashlib.sha256(f"opk4-t2-seed-{idx}".encode("ascii")).digest()
        pub32 = ed25519_public_key(seed)
        h = hashlib.sha512(seed).digest()
        a_bytes = bytearray(h[:32])
        a_bytes[0] &= 248
        a_bytes[31] &= 127
        a_bytes[31] |= 64
        a_scalar = int.from_bytes(a_bytes, "little")
        msg = f"opk4-torsion-batch-msg-{idx}".encode("ascii")
        r_scalar = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % _L
        r_pt = _scalar_mult(r_scalar, _BASE_POINT)
        r_forged_pt = _point_add(r_pt, _T2_PT)
        r_forged_bytes = _encode_point(r_forged_pt)
        k_forged = int.from_bytes(hashlib.sha512(r_forged_bytes + pub32 + msg).digest(), "little") % _L
        s_forged = (r_scalar + k_forged * a_scalar) % _L
        sig64 = r_forged_bytes + s_forged.to_bytes(32, "little")
        items.append((pub32, msg, sig64))
    return items


def _make_valid_pair() -> list[tuple[bytes, bytes, bytes]]:
    items: list[tuple[bytes, bytes, bytes]] = []
    for idx in range(2):
        seed = hashlib.sha256(f"opk4-valid-seed-{idx}".encode("ascii")).digest()
        pub32 = ed25519_public_key(seed)
        msg = f"opk4-valid-msg-{idx}".encode("ascii")
        sig64 = ed25519_sign(seed, msg)
        items.append((pub32, msg, sig64))
    return items


def _run_node_eval(js_body: str, payload: dict) -> dict:
    proc = subprocess.run(
        [NODE_BIN, "-e", js_body],
        input=json.dumps(payload),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Node exited {proc.returncode}: {proc.stderr}")
    return json.loads(proc.stdout.strip())


def _serialize_items(items: list[tuple[bytes, bytes, bytes]]) -> list[dict[str, str]]:
    return [
        {"pubHex": pub.hex(), "msgHex": msg.hex(), "sigHex": sig.hex()}
        for pub, msg, sig in items
    ]


@unittest.skipUnless(NODE_BIN is not None, "node binary required for live WebCrypto parity test")
class TestOpk4WebcryptoSubgroupR128BitRegression(unittest.TestCase):
    def test_t1_two_sig_torsion_r_cancellation_rejected_by_both_py_and_js(self) -> None:
        forged = _make_forged_torsion_pair()
        # Verify each individual signature is genuinely INVALID under strict Ed25519.
        for pub32, msg, sig64 in forged:
            self.assertFalse(ed25519_verify_strict(pub32, msg, sig64))
        # Python default enforce_subgroup_r=True MUST reject.
        self.assertFalse(verify_subgroup_odd_scalar_batch(forged))
        # JS default verifySubgroupOddScalarBatch MUST also reject (enforceSubgroupR=true).
        js = f"""
const fs = require('fs');
const w = require({json.dumps(str(WORKER_JS))});
const inp = JSON.parse(fs.readFileSync(0, 'utf8'));
const items = inp.items.map(it => ({{
  pub32: new Uint8Array(Buffer.from(it.pubHex, 'hex')),
  msg: new Uint8Array(Buffer.from(it.msgHex, 'hex')),
  sig64: new Uint8Array(Buffer.from(it.sigHex, 'hex')),
}}));
(async () => {{
  const defaultRes = await w.verifySubgroupOddScalarBatch(items);
  const optOutRes = await w.verifySubgroupOddScalarBatch(items, {{ enforceSubgroupR: false }});
  process.stdout.write(JSON.stringify({{ defaultRes, optOutRes }}));
}})();
"""
        out = _run_node_eval(js, {"items": _serialize_items(forged)})
        self.assertFalse(out["defaultRes"])
        self.assertTrue(out["optOutRes"])

    def test_t2_pippenger_msm_128_enforces_strict_128bit_bounds_in_js_and_py(self) -> None:
        # Python raises ValueError on 0, -1, 2^128.
        for bad_sc in (0, -1, 1 << 128):
            with self.assertRaises(ValueError):
                pippenger_msm_128([_BASE_POINT], [bad_sc])
        # Use valid pub32 point decoded via edDecodePointStrict.
        valid = _make_valid_pair()
        js_check = f"""
const fs = require('fs');
const w = require({json.dumps(str(WORKER_JS))});
const inp = JSON.parse(fs.readFileSync(0, 'utf8'));
const pt = w.edDecodePointStrict(new Uint8Array(Buffer.from(inp.pubHex, 'hex')));
const results = {{}};
for (const [label, sc] of [['zero', 0n], ['neg', -1n], ['ge128', 1n << 128n]]) {{
  try {{
    w.pippengerMsm128([pt], [sc]);
    results[label] = 'NO_THROW';
  }} catch (e) {{
    results[label] = e.name;
  }}
}}
process.stdout.write(JSON.stringify(results));
"""
        out = _run_node_eval(js_check, {"pubHex": valid[0][0].hex()})
        self.assertEqual(out["zero"], "RangeError")
        self.assertEqual(out["neg"], "RangeError")
        self.assertEqual(out["ge128"], "RangeError")

    def test_t3_custom_weights_bound_parity_and_length_mismatch_rejected_in_js(self) -> None:
        valid = _make_valid_pair()
        # Python rejects wrong length, 0, negative, >=2^128, and even weight under enforce_odd_weights=True.
        self.assertFalse(verify_subgroup_odd_scalar_batch(valid, custom_weights=[3]))
        self.assertFalse(verify_subgroup_odd_scalar_batch(valid, custom_weights=[0, 3]))
        self.assertFalse(verify_subgroup_odd_scalar_batch(valid, custom_weights=[-3, 5]))
        self.assertFalse(verify_subgroup_odd_scalar_batch(valid, custom_weights=[(1 << 128) + 1, 3]))
        self.assertFalse(verify_subgroup_odd_scalar_batch(valid, custom_weights=[2, 3]))
        self.assertTrue(verify_subgroup_odd_scalar_batch(valid, custom_weights=[3, 5]))

        js = f"""
const fs = require('fs');
const w = require({json.dumps(str(WORKER_JS))});
const inp = JSON.parse(fs.readFileSync(0, 'utf8'));
const items = inp.items.map(it => ({{
  pub32: new Uint8Array(Buffer.from(it.pubHex, 'hex')),
  msg: new Uint8Array(Buffer.from(it.msgHex, 'hex')),
  sig64: new Uint8Array(Buffer.from(it.sigHex, 'hex')),
}}));
(async () => {{
  const res = {{
    wrongLen: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [3n] }}),
    zero: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [0n, 3n] }}),
    neg: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [-3n, 5n] }}),
    ge128: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [(1n << 128n) + 1n, 3n] }}),
    evenOddReq: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [2n, 3n] }}),
    validOdd: await w.verifySubgroupOddScalarBatch(items, {{ customWeights: [3n, 5n] }}),
  }};
  process.stdout.write(JSON.stringify(res));
}})();
"""
        out = _run_node_eval(js, {"items": _serialize_items(valid)})
        self.assertFalse(out["wrongLen"])
        self.assertFalse(out["zero"])
        self.assertFalse(out["neg"])
        self.assertFalse(out["ge128"])
        self.assertFalse(out["evenOddReq"])
        self.assertTrue(out["validOdd"])

    def test_t4_s_cancellation_forgery_rejected_by_both_py_and_js(self) -> None:
        valid = _make_valid_pair()
        # Perturb s_0 -> (s_0 + 5) mod L, s_1 -> (s_1 - 3) mod L (cancels under fixed [3, 5] weights
        # if transcript doesn't bind s_i, and fails under transcript-bound Fiat-Shamir).
        (p0, m0, sig0), (p1, m1, sig1) = valid
        s0 = (int.from_bytes(sig0[32:], "little") + 5) % _L
        s1 = (int.from_bytes(sig1[32:], "little") - 3) % _L
        forged = [
            (p0, m0, sig0[:32] + s0.to_bytes(32, "little")),
            (p1, m1, sig1[:32] + s1.to_bytes(32, "little")),
        ]
        self.assertFalse(verify_subgroup_odd_scalar_batch(forged))
        js = f"""
const fs = require('fs');
const w = require({json.dumps(str(WORKER_JS))});
const inp = JSON.parse(fs.readFileSync(0, 'utf8'));
const items = inp.items.map(it => ({{
  pub32: new Uint8Array(Buffer.from(it.pubHex, 'hex')),
  msg: new Uint8Array(Buffer.from(it.msgHex, 'hex')),
  sig64: new Uint8Array(Buffer.from(it.sigHex, 'hex')),
}}));
(async () => {{
  const res = await w.verifySubgroupOddScalarBatch(items);
  process.stdout.write(JSON.stringify({{ res }}));
}})();
"""
        out = _run_node_eval(js, {"items": _serialize_items(forged)})
        self.assertFalse(out["res"])

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
