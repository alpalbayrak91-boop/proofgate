// SPDX-FileCopyrightText: 2026 AlpLab Research
// SPDX-License-Identifier: MIT
// VAIEG v2 Cloudflare Worker WebCrypto RFC 6962 + Ed25519 Parity Verifier.
// Bit-exact counterpart to tools/vaieg_dual_time_merkle_guard.py.
// Integrates OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71:
//   1. [L]A == O prime-subgroup key admission (closes A0 + T2 coset-torsion split).
//   2. z_i |= 1 odd-scalar 4-bit Pippenger MSM cofactorless batch verification.
//   3. StreamingDyadicFrontier RFC 6962/9162 append-only dyadic peak automaton.
// Uses standard globalThis.crypto.subtle (SHA-256, SHA-512, Ed25519) for both
// Cloudflare Workers and Node.js 18+.
// KURAL-3 compliant: zero chr(36) and zero backticks anywhere in source or outputs.

"use strict";

const ED25519_P = (1n << 255n) - 19n;
const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;
const ED25519_COFACTOR = 8;
const ED25519_L_MOD_8 = ED25519_L % 8n;
const ED25519_L_INV_MOD_8 = 5n;
const ED25519_TORSION8_HEX = [
  "0100000000000000000000000000000000000000000000000000000000000000",
  "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  "0000000000000000000000000000000000000000000000000000000000000000",
  "0000000000000000000000000000000000000000000000000000000000000080",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa"
];
const TEXT_ENCODER = new TextEncoder();
const PUBKEY_CACHE = new Map();
const SUBGROUP_KEY_CACHE = new Map();

function modPow(base, exp, mod) {
  let result = 1n;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0n) {
    if (e & 1n) {
      result = (result * b) % mod;
    }
    b = (b * b) % mod;
    e >>= 1n;
  }
  return result;
}

function modInvP(x) {
  return modPow(x, ED25519_P - 2n, ED25519_P);
}

const ED_D = ((ED25519_P - 121665n) * modInvP(121666n)) % ED25519_P;
const ED_I = modPow(2n, (ED25519_P - 1n) / 4n, ED25519_P);
const IDENT_EXT = [0n, 1n, 1n, 0n];

function edDecodePointStrict(buf) {
  if (!buf || buf.length !== 32) {
    return null;
  }
  const sign = (buf[31] >> 7) & 1;
  let y = 0n;
  for (let i = 31; i >= 0; i -= 1) {
    const byteVal = i === 31 ? (buf[i] & 0x7f) : buf[i];
    y = (y << 8n) | BigInt(byteVal);
  }
  if (y >= ED25519_P) {
    return null;
  }
  const y2 = (y * y) % ED25519_P;
  const u = (y2 - 1n + ED25519_P) % ED25519_P;
  const v = (ED_D * y2 + 1n) % ED25519_P;
  const x2 = (u * modInvP(v)) % ED25519_P;
  let x;
  if (x2 === 0n) {
    if (sign === 1) {
      return null;
    }
    x = 0n;
  } else {
    x = modPow(x2, (ED25519_P + 3n) / 8n, ED25519_P);
    if ((x * x) % ED25519_P !== x2) {
      x = (x * ED_I) % ED25519_P;
      if ((x * x) % ED25519_P !== x2) {
        return null;
      }
    }
    if (Number(x & 1n) !== sign) {
      x = ED25519_P - x;
    }
  }
  const lhs = (ED25519_P - ((x * x) % ED25519_P) + y2) % ED25519_P;
  const rhs = (1n + (((ED_D * x) % ED25519_P) * ((x * y2) % ED25519_P))) % ED25519_P;
  if (lhs !== rhs) {
    return null;
  }
  return [x, y, 1n, (x * y) % ED25519_P];
}

const BASE_Y = (4n * modInvP(5n)) % ED25519_P;
const BASE_EXT = (function initBasePoint() {
  const yBytes = new Uint8Array(32);
  let tmp = BASE_Y;
  for (let i = 0; i < 32; i += 1) {
    yBytes[i] = Number(tmp & 0xffn);
    tmp >>= 8n;
  }
  return edDecodePointStrict(yBytes);
})();

function edAdd(p1, p2) {
  const x1 = p1[0];
  const y1 = p1[1];
  const z1 = p1[2];
  const t1 = p1[3];
  const x2 = p2[0];
  const y2 = p2[1];
  const z2 = p2[2];
  const t2 = p2[3];
  const a = ((y1 - x1 + ED25519_P) * (y2 - x2 + ED25519_P)) % ED25519_P;
  const b = ((y1 + x1) * (y2 + x2)) % ED25519_P;
  const c = (((2n * ED_D) % ED25519_P) * ((t1 * t2) % ED25519_P)) % ED25519_P;
  const d = (2n * z1 * z2) % ED25519_P;
  const e = (b - a + ED25519_P) % ED25519_P;
  const f = (d - c + ED25519_P) % ED25519_P;
  const g = (d + c) % ED25519_P;
  const h = (b + a) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edNegate(pt) {
  return [
    (ED25519_P - (pt[0] % ED25519_P)) % ED25519_P,
    pt[1],
    pt[2],
    (ED25519_P - (pt[3] % ED25519_P)) % ED25519_P
  ];
}

function edDouble(pt) {
  const x1 = pt[0];
  const y1 = pt[1];
  const z1 = pt[2];
  const a = (x1 * x1) % ED25519_P;
  const b = (y1 * y1) % ED25519_P;
  const c = (2n * z1 * z1) % ED25519_P;
  const h = (a + b) % ED25519_P;
  const xy = (x1 + y1) % ED25519_P;
  const e = (h - ((xy * xy) % ED25519_P) + ED25519_P) % ED25519_P;
  const g = (a - b + ED25519_P) % ED25519_P;
  const f = (c + g) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edScalarMult(pt, scalar) {
  let q = IDENT_EXT;
  let r = pt;
  let n = scalar;
  while (n > 0n) {
    if (n & 1n) {
      q = edAdd(q, r);
    }
    r = edDouble(r);
    n >>= 1n;
  }
  return q;
}

const WEIGHT_MIN = 1n;
const WEIGHT_MAX_EXCLUSIVE = 1n << 128n;

function validate128BitWeight(weight, requireOdd) {
  let z;
  if (typeof weight === "bigint") {
    z = weight;
  } else if (typeof weight === "number" && Number.isInteger(weight) && Number.isSafeInteger(weight)) {
    z = BigInt(weight);
  } else {
    return { ok: false, value: 0n };
  }
  if (z < WEIGHT_MIN || z >= WEIGHT_MAX_EXCLUSIVE) {
    return { ok: false, value: 0n };
  }
  if (requireOdd && (z & 1n) === 0n) {
    return { ok: false, value: 0n };
  }
  return { ok: true, value: z };
}

function pippengerMsm128(points, scalars128) {
  if (!Array.isArray(points) || !Array.isArray(scalars128) || points.length !== scalars128.length) {
    throw new RangeError("points and scalars128 must have equal length");
  }
  if (points.length === 0) {
    return IDENT_EXT;
  }
  const validatedScalars = new Array(scalars128.length);
  for (let i = 0; i < scalars128.length; i += 1) {
    const chk = validate128BitWeight(scalars128[i], false);
    if (!chk.ok) {
      throw new RangeError("Scalar at index " + String(i) + " violates strict 128-bit bound [1, 2^128 - 1]");
    }
    validatedScalars[i] = chk.value;
  }
  let total = IDENT_EXT;
  for (let win = 31; win >= 0; win -= 1) {
    if (win < 31) {
      total = edDouble(edDouble(edDouble(edDouble(total))));
    }
    const shift = BigInt(win * 4);
    const buckets = new Array(16).fill(null);
    for (let i = 0; i < points.length; i += 1) {
      const nib = Number((validatedScalars[i] >> shift) & 0xfn);
      if (nib !== 0) {
        buckets[nib] = buckets[nib] ? edAdd(buckets[nib], points[i]) : points[i];
      }
    }
    let running = IDENT_EXT;
    let winSum = IDENT_EXT;
    for (let b = 15; b >= 1; b -= 1) {
      if (buckets[b]) {
        running = edAdd(running, buckets[b]);
      }
      winSum = edAdd(winSum, running);
    }
    total = edAdd(total, winSum);
  }
  return total;
}

function edIsIdentity(pt) {
  return (pt[0] % ED25519_P) === 0n && ((pt[1] - pt[2] + ED25519_P) % ED25519_P) === 0n;
}

function edPointsEqual(p1, p2) {
  return (
    (((p1[0] * p2[2] - p2[0] * p1[2]) % ED25519_P) + ED25519_P) % ED25519_P === 0n &&
    (((p1[1] * p2[2] - p2[1] * p1[2]) % ED25519_P) + ED25519_P) % ED25519_P === 0n
  );
}

function edEncodePoint(pt) {
  const zi = modInvP(pt[2]);
  const xp = (pt[0] * zi) % ED25519_P;
  const yp = (pt[1] * zi) % ED25519_P;
  const out = new Uint8Array(32);
  let v = yp;
  for (let i = 0; i < 32; i += 1) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  out[31] |= Number(xp & 1n) << 7;
  return out;
}

function getSubtle() {
  if (!globalThis.crypto || !globalThis.crypto.subtle) {
    throw new Error("WebCrypto subtle API unavailable");
  }
  return globalThis.crypto.subtle;
}

function isHexCharCode(code) {
  return (
    (code >= 48 && code <= 57) ||
    (code >= 65 && code <= 70) ||
    (code >= 97 && code <= 102)
  );
}

function hexToBytes(hexStr) {
  if (typeof hexStr !== "string" || (hexStr.length % 2) !== 0) {
    return null;
  }
  for (let i = 0; i < hexStr.length; i += 1) {
    if (!isHexCharCode(hexStr.charCodeAt(i))) {
      return null;
    }
  }
  const len = hexStr.length / 2;
  const out = new Uint8Array(len);
  for (let i = 0; i < len; i += 1) {
    out[i] = parseInt(hexStr.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function bytesToHex(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i += 1) {
    const h = bytes[i].toString(16);
    out += (h.length === 1 ? "0" + h : h);
  }
  return out;
}

function bytesEqual(a, b) {
  if (!a || !b || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= (a[i] ^ b[i]);
  }
  return diff === 0;
}

function concatBytes(parts) {
  let total = 0;
  for (let i = 0; i < parts.length; i += 1) {
    total += parts[i].length;
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (let i = 0; i < parts.length; i += 1) {
    out.set(parts[i], offset);
    offset += parts[i].length;
  }
  return out;
}

async function sha256Bytes(data) {
  const subtle = getSubtle();
  const buf = await subtle.digest("SHA-256", data);
  return new Uint8Array(buf);
}

async function sha512Bytes(data) {
  const subtle = getSubtle();
  const buf = await subtle.digest("SHA-512", data);
  return new Uint8Array(buf);
}

async function rfc6962LeafHash(data) {
  const prefixed = new Uint8Array(1 + data.length);
  prefixed[0] = 0x00;
  prefixed.set(data, 1);
  return sha256Bytes(prefixed);
}

async function rfc6962NodeHash(left, right) {
  const prefixed = new Uint8Array(1 + left.length + right.length);
  prefixed[0] = 0x01;
  prefixed.set(left, 1);
  prefixed.set(right, 1 + left.length);
  return sha256Bytes(prefixed);
}

function largestPowerOfTwoLessThan(n) {
  let k = 1;
  while ((k * 2) < n) {
    k *= 2;
  }
  return k;
}

class StreamingDyadicFrontier {
  constructor() {
    this.peaks = [];
    this.size = 0;
    this.permanentHashes = 0;
    this.ephemeralFoldHashes = 0;
  }

  async appendLeafHash(leafHash32) {
    let carry = leafHash32;
    let span = 1;
    let permStep = 0;
    while (this.peaks.length > 0 && this.peaks[this.peaks.length - 1].span === span) {
      const leftPeak = this.peaks.pop();
      carry = await rfc6962NodeHash(leftPeak.hash, carry);
      span <<= 1;
      permStep += 1;
    }
    this.peaks.push({ span: span, hash: carry });
    this.size += 1;
    this.permanentHashes += permStep;

    let acc = this.peaks[this.peaks.length - 1].hash;
    let ephemStep = 0;
    for (let i = this.peaks.length - 2; i >= 0; i -= 1) {
      acc = await rfc6962NodeHash(this.peaks[i].hash, acc);
      ephemStep += 1;
    }
    this.ephemeralFoldHashes += ephemStep;
    return {
      root: acc,
      treeSize: this.size,
      permStep: permStep,
      ephemStep: ephemStep,
      totalStepHashes: permStep + ephemStep
    };
  }

  async appendLeafPayload(payload) {
    const lh = await rfc6962LeafHash(payload);
    return this.appendLeafHash(lh);
  }

  async currentRoot() {
    if (this.peaks.length === 0) {
      return sha256Bytes(new Uint8Array(0));
    }
    let acc = this.peaks[this.peaks.length - 1].hash;
    for (let i = this.peaks.length - 2; i >= 0; i -= 1) {
      acc = await rfc6962NodeHash(this.peaks[i].hash, acc);
    }
    return acc;
  }
}

async function computeMerkleRoot(leafPayloads) {
  const n = leafPayloads.length;
  if (n === 0) {
    return sha256Bytes(new Uint8Array(0));
  }
  const leafHashes = new Array(n);
  for (let i = 0; i < n; i += 1) {
    leafHashes[i] = await rfc6962LeafHash(leafPayloads[i]);
  }
  const cache = new Map();
  async function subtreeHash(start, end) {
    const key = String(start) + ":" + String(end);
    if (cache.has(key)) {
      return cache.get(key);
    }
    const length = end - start;
    let h;
    if (length === 1) {
      h = leafHashes[start];
    } else {
      const k = largestPowerOfTwoLessThan(length);
      const left = await subtreeHash(start, start + k);
      const right = await subtreeHash(start + k, end);
      h = await rfc6962NodeHash(left, right);
    }
    cache.set(key, h);
    return h;
  }
  return subtreeHash(0, n);
}

async function verifyInclusionProof(leafHash, leafIndex, treeSize, proof, expectedRoot) {
  if (!Number.isInteger(leafIndex) || !Number.isInteger(treeSize)) {
    return false;
  }
  if (leafIndex < 0 || treeSize <= 0 || leafIndex >= treeSize) {
    return false;
  }
  if (!leafHash || leafHash.length !== 32 || !expectedRoot || expectedRoot.length !== 32) {
    return false;
  }
  if (!Array.isArray(proof)) {
    return false;
  }
  let fn = BigInt(leafIndex);
  let sn = BigInt(treeSize - 1);
  let r = leafHash;
  for (let i = 0; i < proof.length; i += 1) {
    const p = proof[i];
    if (!p || p.length !== 32) {
      return false;
    }
    if (sn === 0n) {
      return false;
    }
    if ((fn & 1n) === 1n || fn === sn) {
      r = await rfc6962NodeHash(p, r);
      while ((fn & 1n) === 0n && fn !== 0n) {
        fn >>= 1n;
        sn >>= 1n;
      }
    } else {
      r = await rfc6962NodeHash(r, p);
    }
    fn >>= 1n;
    sn >>= 1n;
  }
  return sn === 0n && bytesEqual(r, expectedRoot);
}

async function verifyConsistencyProof(firstSize, secondSize, firstRoot, secondRoot, proof) {
  if (!Number.isInteger(firstSize) || !Number.isInteger(secondSize)) {
    return false;
  }
  if (firstSize <= 0 || secondSize < firstSize) {
    return false;
  }
  if (!firstRoot || firstRoot.length !== 32 || !secondRoot || secondRoot.length !== 32) {
    return false;
  }
  if (!Array.isArray(proof)) {
    return false;
  }
  if (firstSize === secondSize) {
    return proof.length === 0 && bytesEqual(firstRoot, secondRoot);
  }
  if (proof.length === 0) {
    return false;
  }
  let fn = BigInt(firstSize - 1);
  let sn = BigInt(secondSize - 1);
  while ((fn & 1n) === 1n) {
    fn >>= 1n;
    sn >>= 1n;
  }
  let idx = 0;
  let fr;
  let sr;
  const fBig = BigInt(firstSize);
  if ((fBig & (fBig - 1n)) === 0n) {
    fr = firstRoot;
    sr = firstRoot;
  } else {
    if (!proof[0] || proof[0].length !== 32) {
      return false;
    }
    fr = proof[0];
    sr = proof[0];
    idx = 1;
  }
  for (let i = idx; i < proof.length; i += 1) {
    const p = proof[i];
    if (!p || p.length !== 32) {
      return false;
    }
    if (sn === 0n) {
      return false;
    }
    if ((fn & 1n) === 1n || fn === sn) {
      fr = await rfc6962NodeHash(p, fr);
      sr = await rfc6962NodeHash(p, sr);
      while ((fn & 1n) === 0n && fn !== 0n) {
        fn >>= 1n;
        sn >>= 1n;
      }
    } else {
      sr = await rfc6962NodeHash(sr, p);
    }
    fn >>= 1n;
    sn >>= 1n;
  }
  return sn === 0n && bytesEqual(fr, firstRoot) && bytesEqual(sr, secondRoot);
}

function decodeLittleEndianBigInt(bytes32) {
  let acc = 0n;
  for (let i = bytes32.length - 1; i >= 0; i -= 1) {
    acc = (acc << 8n) | BigInt(bytes32[i]);
  }
  return acc;
}

const TORSION8_INDEX_MAP = (function buildTorsionIndexMap() {
  const m = new Map();
  for (let i = 0; i < ED25519_TORSION8_HEX.length; i += 1) {
    m.set(ED25519_TORSION8_HEX[i], i);
  }
  return m;
})();

function isZeroOrIdentityPubkey(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return false;
  }
  let allZero = true;
  let isIdentity = (pubkey32[0] === 0x01);
  for (let i = 0; i < 32; i += 1) {
    if (pubkey32[i] !== 0x00) {
      allZero = false;
    }
    if (i > 0 && pubkey32[i] !== 0x00) {
      isIdentity = false;
    }
  }
  return allZero || isIdentity;
}

function isTorsion8Pubkey(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return false;
  }
  return TORSION8_INDEX_MAP.has(bytesToHex(pubkey32));
}

function extractCosetTorsionPoint(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return null;
  }
  const pt = edDecodePointStrict(pubkey32);
  if (pt === null) {
    return null;
  }
  const qPt = edScalarMult(pt, ED25519_L);
  const tPt = edAdd(edDouble(edDouble(qPt)), qPt);
  const tBytes = edEncodePoint(tPt);
  if (!TORSION8_INDEX_MAP.has(bytesToHex(tBytes))) {
    return null;
  }
  return tBytes;
}

function cosetTorsionIndex(pubkey32) {
  const tBytes = extractCosetTorsionPoint(pubkey32);
  if (tBytes === null) {
    return null;
  }
  const idx = TORSION8_INDEX_MAP.get(bytesToHex(tBytes));
  return idx === undefined ? null : idx;
}

function projectToPrimeSubgroup(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return null;
  }
  const pt = edDecodePointStrict(pubkey32);
  if (pt === null) {
    return null;
  }
  const qPt = edScalarMult(pt, ED25519_L);
  const tPt = edAdd(edDouble(edDouble(qPt)), qPt);
  const a0Pt = edAdd(pt, edNegate(tPt));
  return edEncodePoint(a0Pt);
}

function decomposeEd25519Coset(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return {
      valid_point: false,
      coset_index: null,
      torsion_hex: "",
      prime_subgroup_hex: "",
      is_prime_subgroup: false,
      is_torsion8: false
    };
  }
  const pt = edDecodePointStrict(pubkey32);
  if (pt === null) {
    return {
      valid_point: false,
      coset_index: null,
      torsion_hex: "",
      prime_subgroup_hex: "",
      is_prime_subgroup: false,
      is_torsion8: false
    };
  }
  const qPt = edScalarMult(pt, ED25519_L);
  const tPt = edAdd(edDouble(edDouble(qPt)), qPt);
  const tHex = bytesToHex(edEncodePoint(tPt));
  const idx = TORSION8_INDEX_MAP.get(tHex);
  if (idx === undefined) {
    return {
      valid_point: false,
      coset_index: null,
      torsion_hex: "",
      prime_subgroup_hex: "",
      is_prime_subgroup: false,
      is_torsion8: false
    };
  }
  const a0Pt = edAdd(pt, edNegate(tPt));
  const a0Hex = bytesToHex(edEncodePoint(a0Pt));
  const isTorsion = edIsIdentity(a0Pt);
  const isPrimeSub = (idx === 0) && (!isTorsion);
  return {
    valid_point: true,
    coset_index: idx,
    torsion_hex: tHex,
    prime_subgroup_hex: a0Hex,
    is_prime_subgroup: isPrimeSub,
    is_torsion8: isTorsion
  };
}

function verifyPrimeSubgroupKey(pubkey32) {
  if (!pubkey32 || pubkey32.length !== 32) {
    return false;
  }
  const keyHex = bytesToHex(pubkey32);
  if (SUBGROUP_KEY_CACHE.has(keyHex)) {
    return SUBGROUP_KEY_CACHE.get(keyHex);
  }
  const pt = edDecodePointStrict(pubkey32);
  const ok = pt !== null && !edIsIdentity(pt) && edIsIdentity(edScalarMult(pt, ED25519_L));
  if (SUBGROUP_KEY_CACHE.size < 512) {
    SUBGROUP_KEY_CACHE.set(keyHex, ok);
  }
  return ok;
}

async function importEd25519Pubkey(pubkey32) {
  const keyHex = bytesToHex(pubkey32);
  if (PUBKEY_CACHE.has(keyHex)) {
    return PUBKEY_CACHE.get(keyHex);
  }
  const subtle = getSubtle();
  const cryptoKey = await subtle.importKey(
    "raw",
    pubkey32,
    { name: "Ed25519" },
    false,
    ["verify"]
  );
  if (PUBKEY_CACHE.size < 256) {
    PUBKEY_CACHE.set(keyHex, cryptoKey);
  }
  return cryptoKey;
}

async function ed25519VerifyStrict(pubkey32, message, sig64) {
  if (!pubkey32 || pubkey32.length !== 32 || !sig64 || sig64.length !== 64) {
    return false;
  }
  if (!message) {
    return false;
  }
  const sVal = decodeLittleEndianBigInt(sig64.subarray(32, 64));
  if (sVal >= ED25519_L) {
    return false;
  }
  if (isZeroOrIdentityPubkey(pubkey32)) {
    return false;
  }
  if (!verifyPrimeSubgroupKey(pubkey32)) {
    return false;
  }
  try {
    const cryptoKey = await importEd25519Pubkey(pubkey32);
    const subtle = getSubtle();
    const ok = await subtle.verify({ name: "Ed25519" }, cryptoKey, sig64, message);
    return ok === true;
  } catch (_err) {
    return false;
  }
}

function normalizeBatchItems(items) {
  if (!Array.isArray(items)) {
    return null;
  }
  const out = [];
  for (let i = 0; i < items.length; i += 1) {
    const raw = items[i];
    let pub32 = null;
    let msg = null;
    let sig64 = null;
    if (Array.isArray(raw) && raw.length === 3) {
      pub32 = raw[0];
      msg = raw[1];
      sig64 = raw[2];
    } else if (raw && typeof raw === "object") {
      pub32 = raw.pub32;
      msg = raw.msg;
      sig64 = raw.sig64;
    } else {
      return null;
    }
    if (!pub32 || pub32.length !== 32 || !sig64 || sig64.length !== 64 || !msg) {
      return null;
    }
    out.push({ pub32: pub32, msg: msg, sig64: sig64 });
  }
  return out;
}

async function computeBatchTranscriptDigest(items) {
  const norm = normalizeBatchItems(items);
  if (norm === null) {
    return null;
  }
  const parts = [TEXT_ENCODER.encode("OP-K4-ODD-BATCH-TRANSCRIPT-V72:" + String(norm.length) + ":")];
  for (let i = 0; i < norm.length; i += 1) {
    const item = norm[i];
    const lenBuf = new Uint8Array(8);
    let mLen = BigInt(item.msg.length);
    for (let b = 0; b < 8; b += 1) {
      lenBuf[b] = Number(mLen & 0xffn);
      mLen >>= 8n;
    }
    parts.push(item.pub32, item.sig64, lenBuf, item.msg);
  }
  return sha256Bytes(concatBytes(parts));
}

async function deriveFiatShamirOddWeight(transcriptDigest, idx, rBytes, sBytes, pub32, msg, enforceOddWeights) {
  const zPrefix = TEXT_ENCODER.encode("ODD-BATCH-V71-" + String(idx));
  const msgDigest = await sha256Bytes(msg);
  const zSeed = await sha256Bytes(concatBytes([zPrefix, transcriptDigest, rBytes, sBytes, pub32, msgDigest]));
  let z = decodeLittleEndianBigInt(zSeed.subarray(0, 16));
  if (enforceOddWeights !== false) {
    z = z | 1n;
  } else if (z === 0n) {
    z = 1n;
  }
  return z;
}

async function verifySubgroupOddScalarBatch(items, options) {
  if (!Array.isArray(items)) {
    return false;
  }
  if (items.length === 0) {
    return false;
  }
  const norm = normalizeBatchItems(items);
  if (norm === null) {
    return false;
  }
  if (options !== undefined && options !== null && (typeof options !== "object" || Array.isArray(options))) {
    return false;
  }
  const opts = options || {};
  const rawOdd = opts.enforceOddWeights !== undefined ? opts.enforceOddWeights : opts.enforce_odd_weights;
  const rawKey = opts.enforceSubgroupKey !== undefined ? opts.enforceSubgroupKey : opts.enforce_subgroup_key;
  const rawR = opts.enforceSubgroupR !== undefined ? opts.enforceSubgroupR : opts.enforce_subgroup_r;
  const raw128 = opts.enforce128BitBound !== undefined ? opts.enforce128BitBound : opts.enforce_128bit_bound;
  const rawCof = opts.useCofactor8 !== undefined ? opts.useCofactor8 : opts.use_cofactor_8;
  if (
    (rawOdd !== undefined && typeof rawOdd !== "boolean") ||
    (rawKey !== undefined && typeof rawKey !== "boolean") ||
    (rawR !== undefined && typeof rawR !== "boolean") ||
    (raw128 !== undefined && typeof raw128 !== "boolean") ||
    (rawCof !== undefined && typeof rawCof !== "boolean")
  ) {
    return false;
  }
  const enforceOddWeights = rawOdd !== undefined ? rawOdd : true;
  const enforceSubgroupKey = rawKey !== undefined ? rawKey : true;
  const enforceSubgroupR = rawR !== undefined ? rawR : true;
  const enforce128BitBound = raw128 !== undefined ? raw128 : true;
  const useCofactor8 = rawCof !== undefined ? rawCof : false;
  const rawWeightsVal = opts.customWeights !== undefined ? opts.customWeights : opts.custom_weights;
  if (rawWeightsVal !== undefined && rawWeightsVal !== null && !Array.isArray(rawWeightsVal)) {
    return false;
  }
  const rawWeights = Array.isArray(rawWeightsVal) ? rawWeightsVal : null;
  const customWeights = rawWeights;
  if (customWeights !== null && customWeights.length !== norm.length) {
    return false;
  }

  const transcriptDigest = await computeBatchTranscriptDigest(norm);
  if (!transcriptDigest) {
    return false;
  }

  let lhsScalar = 0n;
  const rPts = [];
  const zList = [];
  const keyAcc = new Map();

  for (let i = 0; i < norm.length; i += 1) {
    const item = norm[i];
    const rBytes = item.sig64.subarray(0, 32);
    const sBytes = item.sig64.subarray(32, 64);
    const sVal = decodeLittleEndianBigInt(sBytes);
    if (sVal >= ED25519_L) {
      return false;
    }
    const rPt = edDecodePointStrict(rBytes);
    if (!rPt) {
      return false;
    }
    if (enforceSubgroupR && !edIsIdentity(edScalarMult(rPt, ED25519_L))) {
      return false;
    }
    const pubHex = bytesToHex(item.pub32);
    let entry = keyAcc.get(pubHex);
    if (!entry) {
      if (enforceSubgroupKey && !verifyPrimeSubgroupKey(item.pub32)) {
        return false;
      }
      const aPt = edDecodePointStrict(item.pub32);
      if (!aPt) {
        return false;
      }
      entry = { aPt: aPt, scalarSum: 0n };
      keyAcc.set(pubHex, entry);
    }
    const hDigest = await sha512Bytes(concatBytes([rBytes, item.pub32, item.msg]));
    const k = decodeLittleEndianBigInt(hDigest) % ED25519_L;
    let z;
    if (customWeights !== null) {
      const rawW = customWeights[i];
      if (enforce128BitBound) {
        const chk = validate128BitWeight(rawW, enforceOddWeights);
        if (!chk.ok) {
          return false;
        }
        z = chk.value;
      } else {
        if (typeof rawW !== "bigint" && !(typeof rawW === "number" && Number.isInteger(rawW))) {
          return false;
        }
        z = BigInt(rawW);
        if (z <= 0n) {
          return false;
        }
        if (enforceOddWeights && (z & 1n) === 0n) {
          return false;
        }
      }
    } else {
      z = await deriveFiatShamirOddWeight(transcriptDigest, i, rBytes, sBytes, item.pub32, item.msg, enforceOddWeights);
    }
    lhsScalar = (lhsScalar + z * sVal) % ED25519_L;
    rPts.push(rPt);
    zList.push(z);
    entry.scalarSum = (entry.scalarSum + z * k) % ED25519_L;
  }

  let rhs;
  if (rPts.length === 1) {
    rhs = edScalarMult(rPts[0], zList[0]);
  } else if (enforce128BitBound) {
    rhs = pippengerMsm128(rPts, zList);
  } else {
    rhs = IDENT_EXT;
    for (let i = 0; i < rPts.length; i += 1) {
      rhs = edAdd(rhs, edScalarMult(rPts[i], zList[i]));
    }
  }
  for (const entry of keyAcc.values()) {
    rhs = edAdd(rhs, edScalarMult(entry.aPt, entry.scalarSum));
  }
  let lhs = edScalarMult(BASE_EXT, lhsScalar);
  if (useCofactor8) {
    lhs = edDouble(edDouble(edDouble(lhs)));
    rhs = edDouble(edDouble(edDouble(rhs)));
  }
  return edPointsEqual(lhs, rhs);
}

function sthV2CanonicalBytes(treeSize, timestampUnix, rootHashBytes) {
  const prefix = TEXT_ENCODER.encode(
    "VAIEG-STH-V2\n" + String(treeSize) + ":" + String(timestampUnix) + ":"
  );
  return concatBytes([prefix, rootHashBytes]);
}

function dualTimeSthCanonicalBytes(treeSize, eventTimeUnix, ingestionTimeUnix, rootHashBytes) {
  const prefix = TEXT_ENCODER.encode(
    "VAIEG-DUALTIME-STH-V2\n" +
      String(treeSize) +
      ":" +
      String(eventTimeUnix) +
      ":" +
      String(ingestionTimeUnix) +
      ":"
  );
  return concatBytes([prefix, rootHashBytes]);
}

function canonicalJsonJcsAscii(value) {
  if (value === null || typeof value === "boolean" || typeof value === "number") {
    return JSON.stringify(value);
  }
  if (typeof value === "string") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    const items = [];
    for (let i = 0; i < value.length; i += 1) {
      items.push(canonicalJsonJcsAscii(value[i]));
    }
    return "[" + items.join(",") + "]";
  }
  if (typeof value === "object") {
    const keys = Object.keys(value).sort();
    const pairs = [];
    for (let i = 0; i < keys.length; i += 1) {
      const k = keys[i];
      pairs.push(JSON.stringify(k) + ":" + canonicalJsonJcsAscii(value[k]));
    }
    return "{" + pairs.join(",") + "}";
  }
  throw new Error("Unsupported JCS type");
}

async function verifySignedTreeHead(sthObj, logPubkeyBytes) {
  if (!sthObj || typeof sthObj !== "object") {
    return { ok: false, reason: "STH_INVALID_OBJECT" };
  }
  const treeSize = sthObj.tree_size;
  if (!Number.isInteger(treeSize) || treeSize < 0) {
    return { ok: false, reason: "STH_INVALID_TREE_SIZE" };
  }
  const rootBytes = hexToBytes(sthObj.root_hash_hex);
  const sigBytes = hexToBytes(sthObj.signature_hex);
  if (!rootBytes || rootBytes.length !== 32) {
    return { ok: false, reason: "STH_INVALID_ROOT_HASH" };
  }
  if (!sigBytes || sigBytes.length !== 64) {
    return { ok: false, reason: "STH_INVALID_SIGNATURE_LEN" };
  }
  let msg;
  if (Object.prototype.hasOwnProperty.call(sthObj, "event_time_unix")) {
    const evTime = sthObj.event_time_unix;
    const ingTime = sthObj.ingestion_time_unix;
    if (!Number.isInteger(evTime) || !Number.isInteger(ingTime)) {
      return { ok: false, reason: "DUAL_TIME_INVALID_TIMESTAMPS" };
    }
    if (evTime > ingTime) {
      return { ok: false, reason: "DUAL_TIME_MONOTONICITY_VIOLATION" };
    }
    msg = dualTimeSthCanonicalBytes(treeSize, evTime, ingTime, rootBytes);
  } else {
    const ts = sthObj.timestamp_unix;
    if (!Number.isInteger(ts) || ts < 0) {
      return { ok: false, reason: "STH_INVALID_TIMESTAMP" };
    }
    msg = sthV2CanonicalBytes(treeSize, ts, rootBytes);
  }
  const sigOk = await ed25519VerifyStrict(logPubkeyBytes, msg, sigBytes);
  if (!sigOk) {
    return { ok: false, reason: "STH_BAD_ED25519_SIGNATURE" };
  }
  return { ok: true, reason: "OK" };
}

async function verifySthBatch(sths, defaultPubkeyBytes) {
  if (!Array.isArray(sths)) {
    return false;
  }
  if (sths.length === 0) {
    return true;
  }
  const batchItems = [];
  for (let i = 0; i < sths.length; i += 1) {
    const sthObj = sths[i];
    if (!sthObj || typeof sthObj !== "object") {
      return false;
    }
    const pubBytes = sthObj.public_key_hex ? hexToBytes(sthObj.public_key_hex) : defaultPubkeyBytes;
    const rootBytes = hexToBytes(sthObj.root_hash_hex);
    const sigBytes = hexToBytes(sthObj.signature_hex);
    if (!pubBytes || pubBytes.length !== 32 || !rootBytes || rootBytes.length !== 32 || !sigBytes || sigBytes.length !== 64) {
      return false;
    }
    let msg;
    if (Object.prototype.hasOwnProperty.call(sthObj, "epoch_label")) {
      const payloadObj = {
        anchor_t0_root_hex: sthObj.anchor_t0_root_hex || "",
        epoch_label: sthObj.epoch_label,
        root_hash_hex: sthObj.root_hash_hex,
        schema: "proofgate.rfc6962.sth.v1",
        tree_size: sthObj.tree_size,
        tx_time_ms: sthObj.tx_time_ms,
        valid_time_ms: sthObj.valid_time_ms
      };
      msg = TEXT_ENCODER.encode(canonicalJsonJcsAscii(payloadObj));
    } else if (Object.prototype.hasOwnProperty.call(sthObj, "event_time_unix")) {
      if (!Number.isInteger(sthObj.event_time_unix) || !Number.isInteger(sthObj.ingestion_time_unix) || sthObj.event_time_unix > sthObj.ingestion_time_unix) {
        return false;
      }
      msg = dualTimeSthCanonicalBytes(sthObj.tree_size, sthObj.event_time_unix, sthObj.ingestion_time_unix, rootBytes);
    } else {
      if (!Number.isInteger(sthObj.timestamp_unix) || sthObj.timestamp_unix < 0) {
        return false;
      }
      msg = sthV2CanonicalBytes(sthObj.tree_size, sthObj.timestamp_unix, rootBytes);
    }
    batchItems.push({ pub32: pubBytes, msg: msg, sig64: sigBytes });
  }
  return verifySubgroupOddScalarBatch(batchItems);
}

async function evaluateVector(vec) {
  const kind = vec.kind;
  if (kind === "root") {
    const payloads = [];
    for (let i = 0; i < vec.leaves_hex.length; i += 1) {
      const b = hexToBytes(vec.leaves_hex[i]);
      if (!b) {
        return { id: vec.id, accepted: false, root_hex: "", reason: "BAD_HEX" };
      }
      payloads.push(b);
    }
    const root = await computeMerkleRoot(payloads);
    const rootHex = bytesToHex(root);
    const match = (rootHex === vec.expected_root_hex);
    return {
      id: vec.id,
      accepted: match,
      root_hex: rootHex,
      reason: match ? "OK" : "ROOT_MISMATCH"
    };
  }
  if (kind === "stream_merkle") {
    if (!Array.isArray(vec.leaves_hex)) {
      return { id: vec.id, accepted: false, root_hex: "", reason: "BAD_LEAVES" };
    }
    const frontier = new StreamingDyadicFrontier();
    for (let i = 0; i < vec.leaves_hex.length; i += 1) {
      const b = hexToBytes(vec.leaves_hex[i]);
      if (!b) {
        return { id: vec.id, accepted: false, root_hex: "", reason: "BAD_HEX" };
      }
      await frontier.appendLeafPayload(b);
    }
    const root = await frontier.currentRoot();
    const rootHex = bytesToHex(root);
    const match = vec.expected_root_hex ? (rootHex === vec.expected_root_hex) : true;
    return {
      id: vec.id,
      accepted: match,
      root_hex: rootHex,
      tree_size: frontier.size,
      permanent_hashes: frontier.permanentHashes,
      ephemeral_fold_hashes: frontier.ephemeralFoldHashes,
      total_internal_hashes: frontier.permanentHashes + frontier.ephemeralFoldHashes,
      reason: match ? "OK" : "STREAM_ROOT_MISMATCH"
    };
  }
  if (kind === "inclusion") {
    const leafHash = vec.leaf_payload_hex !== undefined
      ? await rfc6962LeafHash(hexToBytes(vec.leaf_payload_hex))
      : hexToBytes(vec.leaf_hash_hex);
    const expectedRoot = hexToBytes(vec.expected_root_hex);
    const proof = [];
    for (let i = 0; i < vec.proof_hex.length; i += 1) {
      const p = hexToBytes(vec.proof_hex[i]);
      if (!p) {
        return { id: vec.id, accepted: false, reason: "BAD_PROOF_HEX" };
      }
      proof.push(p);
    }
    const ok = await verifyInclusionProof(
      leafHash,
      vec.leaf_index,
      vec.tree_size,
      proof,
      expectedRoot
    );
    return { id: vec.id, accepted: ok, reason: ok ? "OK" : "INCLUSION_FAIL" };
  }
  if (kind === "consistency") {
    const firstRoot = hexToBytes(vec.first_root_hex);
    const secondRoot = hexToBytes(vec.second_root_hex);
    const proof = [];
    for (let i = 0; i < vec.proof_hex.length; i += 1) {
      const p = hexToBytes(vec.proof_hex[i]);
      if (!p) {
        return { id: vec.id, accepted: false, reason: "BAD_PROOF_HEX" };
      }
      proof.push(p);
    }
    const ok = await verifyConsistencyProof(
      vec.first_size,
      vec.second_size,
      firstRoot,
      secondRoot,
      proof
    );
    return { id: vec.id, accepted: ok, reason: ok ? "OK" : "CONSISTENCY_FAIL" };
  }
  if (kind === "sth") {
    const pubkey = hexToBytes(vec.pubkey_hex);
    const res = await verifySignedTreeHead(vec.sth, pubkey);
    return { id: vec.id, accepted: res.ok, reason: res.reason };
  }
  if (kind === "ed25519") {
    const pubkey = hexToBytes(vec.pubkey_hex);
    const msg = hexToBytes(vec.message_hex);
    const sig = hexToBytes(vec.signature_hex);
    const ok = await ed25519VerifyStrict(pubkey, msg, sig);
    return { id: vec.id, accepted: ok, reason: ok ? "OK" : "ED25519_FAIL" };
  }
  if (kind === "subgroup_key") {
    const pubkey = hexToBytes(vec.pubkey_hex);
    const ok = verifyPrimeSubgroupKey(pubkey);
    return { id: vec.id, accepted: ok, reason: ok ? "OK" : "SUBGROUP_KEY_REJECTED" };
  }
  if (kind === "coset_inspect") {
    const pubkey = hexToBytes(vec.pubkey_hex);
    const dec = decomposeEd25519Coset(pubkey);
    return Object.assign(
      {
        id: vec.id,
        accepted: dec.is_prime_subgroup,
        reason: dec.is_prime_subgroup ? "OK" : (dec.valid_point ? "SUBGROUP_KEY_REJECTED" : "INVALID_CURVE_POINT")
      },
      dec
    );
  }
  if (kind === "batch_ed25519") {
    if (!Array.isArray(vec.items)) {
      return { id: vec.id, accepted: false, reason: "BAD_BATCH_ITEMS" };
    }
    const decoded = [];
    for (let i = 0; i < vec.items.length; i += 1) {
      const rawItem = vec.items[i];
      const pub32 = hexToBytes(rawItem.pubkey_hex);
      const msg = hexToBytes(rawItem.message_hex);
      const sig64 = hexToBytes(rawItem.signature_hex);
      if (!pub32 || !msg || !sig64) {
        return { id: vec.id, accepted: false, reason: "BAD_BATCH_HEX" };
      }
      decoded.push({ pub32: pub32, msg: msg, sig64: sig64 });
    }
    const ok = await verifySubgroupOddScalarBatch(decoded, vec.options || {});
    return {
      id: vec.id,
      accepted: ok,
      count: decoded.length,
      reason: ok ? "OK" : "BATCH_ED25519_FAIL"
    };
  }
  return { id: vec.id, accepted: false, reason: "UNKNOWN_KIND" };
}

function jsonResponse(obj, status) {
  const body = JSON.stringify(obj);
  return new Response(body, {
    status: status,
    headers: { "content-type": "application/json; charset=utf-8" }
  });
}

async function handleFetch(request) {
  const url = new URL(request.url);
  const path = url.pathname;
  if (request.method === "GET" && path === "/health") {
    return jsonResponse({
      status: "ok",
      engine: "cf_vaieg_v2_webcrypto_worker",
      guard: "OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71",
      chr36_count: 0
    }, 200);
  }
  if (request.method !== "POST") {
    return jsonResponse({ ok: false, reason: "METHOD_NOT_ALLOWED" }, 405);
  }
  let body;
  try {
    body = await request.json();
  } catch (_err) {
    return jsonResponse({ ok: false, reason: "INVALID_JSON" }, 400);
  }
  if (path === "/verify/inclusion") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "inclusion" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/consistency") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "consistency" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/sth") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "sth" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/subgroup-key") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "subgroup_key" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/coset") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "coset_inspect" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/batch") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "batch_ed25519" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/stream-root") {
    const res = await evaluateVector(Object.assign({ id: 0, kind: "stream_merkle" }, body));
    return jsonResponse(res, res.accepted ? 200 : 422);
  }
  if (path === "/verify/bundle") {
    const sthRes = await evaluateVector(Object.assign({ id: 0, kind: "sth" }, body.sth_check || {}));
    const consRes = await evaluateVector(Object.assign({ id: 1, kind: "consistency" }, body.consistency_check || {}));
    const incRes = await evaluateVector(Object.assign({ id: 2, kind: "inclusion" }, body.inclusion_check || {}));
    const allOk = sthRes.accepted && consRes.accepted && incRes.accepted;
    return jsonResponse({ ok: allOk, sth: sthRes, consistency: consRes, inclusion: incRes }, allOk ? 200 : 422);
  }
  return jsonResponse({ ok: false, reason: "NOT_FOUND" }, 404);
}

const workerApi = {
  ED25519_P: ED25519_P,
  ED25519_L: ED25519_L,
  ED25519_COFACTOR: ED25519_COFACTOR,
  ED25519_L_MOD_8: ED25519_L_MOD_8,
  ED25519_L_INV_MOD_8: ED25519_L_INV_MOD_8,
  ED25519_TORSION8_HEX: ED25519_TORSION8_HEX,
  hexToBytes: hexToBytes,
  bytesToHex: bytesToHex,
  sha256Bytes: sha256Bytes,
  sha512Bytes: sha512Bytes,
  rfc6962LeafHash: rfc6962LeafHash,
  rfc6962NodeHash: rfc6962NodeHash,
  largestPowerOfTwoLessThan: largestPowerOfTwoLessThan,
  StreamingDyadicFrontier: StreamingDyadicFrontier,
  computeMerkleRoot: computeMerkleRoot,
  verifyInclusionProof: verifyInclusionProof,
  verifyConsistencyProof: verifyConsistencyProof,
  edDecodePointStrict: edDecodePointStrict,
  edEncodePoint: edEncodePoint,
  edAdd: edAdd,
  edNegate: edNegate,
  edDouble: edDouble,
  edScalarMult: edScalarMult,
  edIsIdentity: edIsIdentity,
  edPointsEqual: edPointsEqual,
  validate128BitWeight: validate128BitWeight,
  pippengerMsm128: pippengerMsm128,
  isZeroOrIdentityPubkey: isZeroOrIdentityPubkey,
  isTorsion8Pubkey: isTorsion8Pubkey,
  extractCosetTorsionPoint: extractCosetTorsionPoint,
  cosetTorsionIndex: cosetTorsionIndex,
  projectToPrimeSubgroup: projectToPrimeSubgroup,
  decomposeEd25519Coset: decomposeEd25519Coset,
  verifyPrimeSubgroupKey: verifyPrimeSubgroupKey,
  ed25519VerifyStrict: ed25519VerifyStrict,
  computeBatchTranscriptDigest: computeBatchTranscriptDigest,
  deriveFiatShamirOddWeight: deriveFiatShamirOddWeight,
  verifySubgroupOddScalarBatch: verifySubgroupOddScalarBatch,
  sthV2CanonicalBytes: sthV2CanonicalBytes,
  dualTimeSthCanonicalBytes: dualTimeSthCanonicalBytes,
  canonicalJsonJcsAscii: canonicalJsonJcsAscii,
  verifySignedTreeHead: verifySignedTreeHead,
  verifySthBatch: verifySthBatch,
  evaluateVector: evaluateVector,
  fetch: handleFetch
};

if (typeof module !== "undefined" && module.exports) {
  module.exports = workerApi;
}
if (typeof globalThis !== "undefined") {
  globalThis.VaiegV2WebCryptoWorker = workerApi;
}

async function runBatchCli() {
  const fs = require("fs");
  const rawInput = fs.readFileSync(0, "utf8");
  const lines = rawInput.split("\n");
  const vectors = [];
  for (let i = 0; i < lines.length; i += 1) {
    const trimmed = lines[i].trim();
    if (trimmed.length > 0) {
      vectors.push(JSON.parse(trimmed));
    }
  }
  const chunkSize = 64;
  const results = new Array(vectors.length);
  for (let i = 0; i < vectors.length; i += chunkSize) {
    const end = Math.min(i + chunkSize, vectors.length);
    const batch = [];
    for (let j = i; j < end; j += 1) {
      batch.push(evaluateVector(vectors[j]));
    }
    const resolved = await Promise.all(batch);
    for (let j = 0; j < resolved.length; j += 1) {
      results[i + j] = resolved[j];
    }
  }
  process.stdout.write(JSON.stringify({ count: results.length, results: results }) + "\n");
}

if (typeof require !== "undefined" && typeof module !== "undefined" && require.main === module) {
  if (process.argv.indexOf("--batch-parity") !== -1) {
    runBatchCli().catch(function (err) {
      process.stderr.write("BATCH_ERROR: " + String(err) + "\n");
      process.exit(1);
    });
  } else if (process.argv.indexOf("--selftest-fetch") !== -1) {
    handleFetch(new Request("https://vaieg.alplab.local/health", { method: "GET" }))
      .then(function (resp) { return resp.text(); })
      .then(function (txt) { process.stdout.write(txt + "\n"); })
      .catch(function (err) {
        process.stderr.write("FETCH_ERROR: " + String(err) + "\n");
        process.exit(1);
      });
  }
}
