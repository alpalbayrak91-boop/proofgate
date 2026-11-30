#!/usr/bin/env node
/**
 * AlpLab KONU-4-ONCU-ARGE-VITRIN | Paket: HIBRIT-KESIF-202611301035-A8F292
 * WebCrypto Ed25519 + RFC 9162/6962 Domain-Separated SHA-256 Merkle Tree
 * + Inclusion & Consistency Proofs + Adversarial Tamper Suite + Timing Benchmarks
 *
 * Zero external dependencies. Uses Node.js standard `node:crypto` WebCrypto API.
 */

import { webcrypto } from 'node:crypto';
import { performance } from 'node:perf_hooks';

const subtle = webcrypto.subtle;
const encoder = new TextEncoder();

// Ed25519 base point subgroup order L = 2^252 + 27742317777372353535851937790883648493n (RFC 8032)
const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;

// 32 real recent agent outputs retrieved from AlpLab PG17 `public.alplab_cikti_arsiv` (2026-11-30 10:26-10:29 UTC)
export const LIVE_AGENT_OUTPUTS = [
  { paket: 'TAKIP-EYLEM-803-MAIN-CI-20261201', sha256: 'a7d14168b125b535675324583f044b47d1ce9585ce99c2c93dc6d8bbb75cb726', chars: 1462, ts: '2026-11-30T10:29:33.841763Z' },
  { paket: 'SAAT-mahokardas1-202611300905#1', sha256: 'ed5694836cc68c7017ac7b5777266027b9b72912bc2d296432f71e48a49830e6', chars: 5099, ts: '2026-11-30T10:29:33.491858Z' },
  { paket: 'SAAT-mahokardas1-202611300905#2', sha256: '074b569d55b9d35f44b987d7af60b61a5e86cc7a0119e66d9cba63e567418cf3', chars: 9843, ts: '2026-11-30T10:29:33.486370Z' },
  { paket: 'SAAT-keremp309-202611300605#1', sha256: 'b3ccb1ef30dd29261da3ff1e9276b967cc71e5212d1d9c2497c04a08d211c6cd', chars: 2651, ts: '2026-11-30T10:29:33.382712Z' },
  { paket: 'SAAT-keremp309-202611300605#2', sha256: 'd41094d756eee73fcbedbb19b3987467d00924e79417eb986490aebd8c6b0084', chars: 2559, ts: '2026-11-30T10:29:33.379584Z' },
  { paket: 'SAAT-keremp309-202611300605#3', sha256: '3c19571c5c05d199c78083cc2d29c6dd88c56bf5ea6cde81ee47aff1672d93ba', chars: 1130, ts: '2026-11-30T10:29:33.374352Z' },
  { paket: 'SAAT-hortazork-202611300905', sha256: '146a5dfcbb8e3483b0fcff24ff4bde7c63c475f1dd6e0dacc247d090d372ccfd', chars: 12729, ts: '2026-11-30T10:29:33.158131Z' },
  { paket: 'SAAT-fsporkulubu9-202611300935', sha256: '10d6bc174fc0c6981e7c703d9d0fedf4c07948966da4179dd6f739332e855327', chars: 1197, ts: '2026-11-30T10:29:31.913979Z' },
  { paket: 'SAAT-alpeinstein2-202611300750#1', sha256: '85c8b3e5e855780ce6d248103c3c6d7d87d0f355940736068b2c18244e392b4c', chars: 2396, ts: '2026-11-30T10:29:29.623728Z' },
  { paket: 'SAAT-alpeinstein2-202611300750#2', sha256: '0e7612a686adf0fc467674a3564b4170e646cce178cec18b2d94519fd9ef1fe6', chars: 3355, ts: '2026-11-30T10:29:29.620289Z' },
  { paket: 'SAAT-alpeinstein2-202611300520-D3', sha256: '08fd366353fcb1d526c49802e56e3954d08c7bca57c0afc402f3e286796a1ccc', chars: 3508, ts: '2026-11-30T10:29:29.600765Z' },
  { paket: 'SAAT-alpeinstein2-202611292350', sha256: 'ad8711ee6e836392a8ca7c07beabf181eaef5ef9a61620bdbc5f58999a343557', chars: 4847, ts: '2026-11-30T10:29:29.570580Z' },
  { paket: 'FLEX-202611300509-4CF5B6', sha256: '63c212007ab636ff9e16ce50a3d0eb48398c06339dcddcd3f6d0918587fbadc1', chars: 5252, ts: '2026-11-30T10:29:26.003137Z' },
  { paket: 'FLEX-202611292031-91D84D', sha256: '399e0815eec4b5f405015ffae7bd9c040b94c3803d2b07bb451898f807426fec', chars: 611, ts: '2026-11-30T10:29:25.986240Z' },
  { paket: 'FLEX-202611291738-739E30', sha256: '0cd67352fa77b868656ef85e8e46fd98bf6b0ec5bd34ba22c38195e8495aa42d', chars: 5622, ts: '2026-11-30T10:29:25.953915Z' },
  { paket: 'EYLEM-9707-11301151', sha256: '9bcf7a19e1d0e73fefb4fe902defafc2804ab89ad9c338ba7e5d508dce9891d2', chars: 6485, ts: '2026-11-30T10:29:24.010019Z' },
  { paket: 'EYLEM-803-11301151', sha256: '9ff2eb81eaa6c7a4795180e9911da0a270c16324580698dac05483827b5c7f77', chars: 6339, ts: '2026-11-30T10:29:24.006243Z' },
  { paket: 'EYLEM-708-11301151', sha256: '22d6e6246cfe82287db479541572a4ecbcaa222c540fb2c15fb5998a40be3c04', chars: 1101, ts: '2026-11-30T10:29:24.004085Z' },
  { paket: 'EYLEM-2522-11301151', sha256: '05edfc24fb76f760e1d2db813bb3e283cfa8c98bf02a585af488f8e58edd6c53', chars: 6322, ts: '2026-11-30T10:29:24.000650Z' },
  { paket: 'EYLEM-18355-ROUTER-SYNC#1', sha256: '79f4af31abf55596bac3aa8d82e109b32e17bcc6a086d06eb2ce114dbab89c60', chars: 3290, ts: '2026-11-30T10:29:23.997308Z' },
  { paket: 'EYLEM-18355-ROUTER-SYNC#2', sha256: '7039f52b496d31f6686ba58221db9de4e7a28e8f98b333b42c86bdb9af0ecc20', chars: 1398, ts: '2026-11-30T10:29:23.994162Z' },
  { paket: 'EYLEM-18355-11301146', sha256: '8cebfb6dc1d96440790a55185287d8ce920c6f74524ac87f5e0401db9b3c77fa', chars: 6085, ts: '2026-11-30T10:29:17.840324Z' },
  { paket: 'rollout-2026-11-30T13-05-21', sha256: '54a87b63a3d7f4fab1702d45a01b303e49ea0fb5033c42ccfdbd2397fd142dbd', chars: 85721, ts: '2026-11-30T10:26:10.780443Z' },
  { paket: 'claude-a5f04d67', sha256: 'e0000efa6741b753dd67985e2b5d4c0205785196036307f1d99a718c16b1683a', chars: 425, ts: '2026-11-30T10:26:10.710343Z' },
  { paket: 'claude-f5dd5e8c', sha256: '1ff345a7437bd0eb92ab00c67ad5409f0f834e0d384b4449d05f6c925b84d50c', chars: 425, ts: '2026-11-30T10:26:10.695364Z' },
  { paket: 'agy-aile2-df7be7dc', sha256: '3d58838b9fab6ba3fa7c4a54a68709ae898b9104f5af7a7e260ee1aa74922d59', chars: 155303, ts: '2026-11-30T10:26:10.626455Z' },
  { paket: 'agy-aile2-b4fbcaff', sha256: '6373578c68dc76def746126b54e28fb46e829e2c7c45a5e126761f9b0e6a543c', chars: 13011, ts: '2026-11-30T10:26:10.528802Z' },
  { paket: 'agy-selmanbey72-4a3fc9bc', sha256: '5ef1f4e179bfa93d3cf9d3764ce3bb4c3d5d112d0ab8da6c0874b648375133f8', chars: 2934, ts: '2026-11-30T10:26:10.506167Z' },
  { paket: 'agy-selmanbey72-962ff986', sha256: '2665d6f264870f53f4d0c3d063b338cc5595c2d7089b9376d538f92fed352dbc', chars: 2934, ts: '2026-11-30T10:26:10.479327Z' },
  { paket: 'agy-selmanbey72-a7ff3389', sha256: '5afad47649596a5c93a3e34479034f90cdcbcb34a106cff618b0d05944e92b01', chars: 2934, ts: '2026-11-30T10:26:10.457147Z' },
  { paket: 'agy-alchengtang7-df7be7dc', sha256: '3d58838b9fab6ba3fa7c4a54a68709ae898b9104f5af7a7e260ee1aa74922d59', chars: 155303, ts: '2026-11-30T10:26:10.375697Z' },
  { paket: 'agy-alchengtang7-b4fbcaff', sha256: '6373578c68dc76def746126b54e28fb46e829e2c7c45a5e126761f9b0e6a543c', chars: 13011, ts: '2026-11-30T10:26:10.282622Z' },
];

export function toHex(bytes) {
  return Buffer.from(bytes).toString('hex');
}

export function concatBytes(...arrays) {
  const total = arrays.reduce((acc, a) => acc + a.length, 0);
  const out = new Uint8Array(total);
  let offset = 0;
  for (const a of arrays) {
    out.set(a, offset);
    offset += a.length;
  }
  return out;
}

export function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) diff |= a[i] ^ b[i];
  return diff === 0;
}

export function leBytesToBigInt(bytes) {
  let v = 0n;
  for (let i = bytes.length - 1; i >= 0; i--) {
    v = (v << 8n) | BigInt(bytes[i]);
  }
  return v;
}

export function bigIntToLeBytes(v, len) {
  const out = new Uint8Array(len);
  let cur = v;
  for (let i = 0; i < len; i++) {
    out[i] = Number(cur & 0xffn);
    cur >>= 8n;
  }
  return out;
}

export function isCanonicalEd25519Scalar(sigBytes) {
  if (sigBytes.length !== 64) return false;
  const s = leBytesToBigInt(sigBytes.subarray(32, 64));
  return s < ED25519_L;
}

export async function sha256(bytes) {
  const buf = await subtle.digest('SHA-256', bytes);
  return new Uint8Array(buf);
}

export async function hashLeaf(payloadBytes) {
  return sha256(concatBytes(new Uint8Array([0x00]), payloadBytes));
}

export async function hashNode(leftBytes, rightBytes) {
  return sha256(concatBytes(new Uint8Array([0x01]), leftBytes, rightBytes));
}

function largestPowerOfTwoLessThan(n) {
  let k = 1;
  while ((k << 1) < n) k <<= 1;
  return k;
}

export async function merkleRoot(leafHashes) {
  const n = leafHashes.length;
  if (n === 0) return sha256(new Uint8Array(0));
  if (n === 1) return leafHashes[0];
  const k = largestPowerOfTwoLessThan(n);
  const [left, right] = await Promise.all([
    merkleRoot(leafHashes.slice(0, k)),
    merkleRoot(leafHashes.slice(k)),
  ]);
  return hashNode(left, right);
}

export async function buildInclusionProof(leafHashes, idx) {
  const n = leafHashes.length;
  if (idx < 0 || idx >= n) throw new RangeError(`idx ${idx} out of range [0, ${n})`);
  if (n === 1) return [];
  const k = largestPowerOfTwoLessThan(n);
  if (idx < k) {
    const [subProof, rightRoot] = await Promise.all([
      buildInclusionProof(leafHashes.slice(0, k), idx),
      merkleRoot(leafHashes.slice(k)),
    ]);
    return [...subProof, { dir: 'R', hash: rightRoot }];
  } else {
    const [subProof, leftRoot] = await Promise.all([
      buildInclusionProof(leafHashes.slice(k), idx - k),
      merkleRoot(leafHashes.slice(0, k)),
    ]);
    return [...subProof, { dir: 'L', hash: leftRoot }];
  }
}

export async function verifyInclusionProof(leafBytes, proof, expectedRoot) {
  let acc = await hashLeaf(leafBytes);
  for (const step of proof) {
    if (step.dir === 'R') {
      acc = await hashNode(acc, step.hash);
    } else if (step.dir === 'L') {
      acc = await hashNode(step.hash, acc);
    } else {
      return false;
    }
  }
  return bytesEqual(acc, expectedRoot);
}

export async function buildConsistencyProof(leafHashes, m) {
  const n = leafHashes.length;
  if (m <= 0 || m > n) throw new RangeError(`m=${m} invalid for n=${n}`);
  if (m === n) return [];

  async function subproof(subM, leaves, b) {
    const subN = leaves.length;
    if (subM === subN) {
      return b ? [] : [await merkleRoot(leaves)];
    }
    const k = largestPowerOfTwoLessThan(subN);
    if (subM <= k) {
      const [p, rightHash] = await Promise.all([
        subproof(subM, leaves.slice(0, k), b),
        merkleRoot(leaves.slice(k)),
      ]);
      return [...p, rightHash];
    } else {
      const [p, leftHash] = await Promise.all([
        subproof(subM - k, leaves.slice(k), false),
        merkleRoot(leaves.slice(0, k)),
      ]);
      return [...p, leftHash];
    }
  }

  return subproof(m, leafHashes, true);
}

export async function verifyConsistencyProof(m, n, oldRoot, newRoot, proof) {
  if (m === 0 || m > n) return false;
  if (m === n) return proof.length === 0 && bytesEqual(oldRoot, newRoot);
  if (proof.length === 0) return false;

  const isPowerOf2 = (x) => (x & (x - 1)) === 0;
  const path = isPowerOf2(m) ? [oldRoot, ...proof] : [...proof];

  let fn = m - 1;
  let sn = n - 1;
  while ((fn & 1) === 1) {
    fn >>= 1;
    sn >>= 1;
  }

  let fr = path[0];
  let sr = path[0];

  for (let i = 1; i < path.length; i++) {
    const c = path[i];
    if (sn === 0) return false;
    if ((fn & 1) === 1 || fn === sn) {
      fr = await hashNode(c, fr);
      sr = await hashNode(c, sr);
      while (fn !== 0 && (fn & 1) === 0) {
        fn >>= 1;
        sn >>= 1;
      }
    } else {
      sr = await hashNode(sr, c);
    }
    fn >>= 1;
    sn >>= 1;
  }

  return sn === 0 && bytesEqual(fr, oldRoot) && bytesEqual(sr, newRoot);
}

function stats(arr) {
  const sorted = [...arr].sort((a, b) => a - b);
  const sum = sorted.reduce((a, b) => a + b, 0);
  const mean = sum / sorted.length;
  const median = sorted[Math.floor(sorted.length / 2)];
  const p95 = sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * 0.95))];
  return {
    n: sorted.length,
    mean_ms: Number(mean.toFixed(4)),
    median_ms: Number(median.toFixed(4)),
    p95_ms: Number(p95.toFixed(4)),
    min_ms: Number(sorted[0].toFixed(4)),
    max_ms: Number(sorted[sorted.length - 1].toFixed(4)),
  };
}

async function run() {
  const paketKodu = 'HIBRIT-KESIF-202611301035-A8F292';
  const generatedAtUtc = new Date().toISOString();

  const tKey0 = performance.now();
  const keyPair = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const keygenMs = performance.now() - tKey0;

  const rawPub = new Uint8Array(await subtle.exportKey('raw', keyPair.publicKey));
  const jwkPub = await subtle.exportKey('jwk', keyPair.publicKey);
  const jwkCanonical = JSON.stringify({ crv: jwkPub.crv, kty: jwkPub.kty, x: jwkPub.x });
  const jwkThumbprintHex = toHex(await sha256(encoder.encode(jwkCanonical)));

  const canonicalPayloads = LIVE_AGENT_OUTPUTS.map((r, i) =>
    encoder.encode(JSON.stringify({ idx: i, paket: r.paket, sha256: r.sha256, chars: r.chars, ts: r.ts }))
  );

  const tHash0 = performance.now();
  const leafHashes = await Promise.all(canonicalPayloads.map((p) => hashLeaf(p)));
  const leafHashMs = performance.now() - tHash0;

  const tTree0 = performance.now();
  const root32 = await merkleRoot(leafHashes);
  const treeBuildMs = performance.now() - tTree0;

  const inclLatencies = [];
  let inclPass = 0;
  for (let i = 0; i < canonicalPayloads.length; i++) {
    const proof = await buildInclusionProof(leafHashes, i);
    const t0 = performance.now();
    const ok = await verifyInclusionProof(canonicalPayloads[i], proof, root32);
    inclLatencies.push(performance.now() - t0);
    if (ok) inclPass++;
  }

  const root16 = await merkleRoot(leafHashes.slice(0, 16));
  const consProof16_32 = await buildConsistencyProof(leafHashes, 16);
  const cons16_32_ok = await verifyConsistencyProof(16, 32, root16, root32, consProof16_32);

  const root19 = await merkleRoot(leafHashes.slice(0, 19));
  const consProof19_32 = await buildConsistencyProof(leafHashes, 19);
  const cons19_32_ok = await verifyConsistencyProof(19, 32, root19, root32, consProof19_32);

  const sthString = `ALPLAB-MERKLE-STH-V1|${paketKodu}|${canonicalPayloads.length}|${toHex(root32)}|${generatedAtUtc}`;
  const sthBytes = encoder.encode(sthString);

  const tSign0 = performance.now();
  const signature = new Uint8Array(await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, sthBytes));
  const signMs = performance.now() - tSign0;

  const tVer0 = performance.now();
  const verifyOk = await subtle.verify({ name: 'Ed25519' }, keyPair.publicKey, signature, sthBytes);
  const verifyMs = performance.now() - tVer0;
  const canonicalSOk = isCanonicalEd25519Scalar(signature);

  const sampleProof = await buildInclusionProof(leafHashes, 7);

  const badLeaf = new Uint8Array(canonicalPayloads[7]);
  badLeaf[0] ^= 0x01;
  const atk1Rejected = !(await verifyInclusionProof(badLeaf, sampleProof, root32));

  const badProof = sampleProof.map((s, idx) =>
    idx === 0 ? { dir: s.dir, hash: concatBytes(new Uint8Array([s.hash[0] ^ 0x01]), s.hash.subarray(1)) } : s
  );
  const atk2Rejected = !(await verifyInclusionProof(canonicalPayloads[7], badProof, root32));

  const badSig = new Uint8Array(signature);
  badSig[10] ^= 0x80;
  const atk3Rejected = !(await subtle.verify({ name: 'Ed25519' }, keyPair.publicKey, badSig, sthBytes));

  const sVal = leBytesToBigInt(signature.subarray(32, 64));
  const malleableSig = new Uint8Array(signature);
  malleableSig.set(bigIntToLeBytes(sVal + ED25519_L, 32), 32);
  const atk4CanonicalRejected = !isCanonicalEd25519Scalar(malleableSig);
  const atk4WebCryptoRejected = !(await subtle.verify({ name: 'Ed25519' }, keyPair.publicKey, malleableSig, sthBytes));

  const secondPreimageLeaf = concatBytes(leafHashes[0], leafHashes[1]);
  const atk5Rejected = !bytesEqual(await hashLeaf(secondPreimageLeaf), await hashNode(leafHashes[0], leafHashes[1]));

  const otherKey = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const atk6Rejected = !(await subtle.verify({ name: 'Ed25519' }, otherKey.publicKey, signature, sthBytes));

  const badOldRoot = new Uint8Array(root19);
  badOldRoot[31] ^= 0x01;
  const atk7Rejected = !(await verifyConsistencyProof(19, 32, badOldRoot, root32, consProof19_32));

  const keygenTimes = [];
  for (let i = 0; i < 50; i++) {
    const t0 = performance.now();
    await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
    keygenTimes.push(performance.now() - t0);
  }

  const signTimes = [];
  const verifyTimes = [];
  for (let i = 0; i < 200; i++) {
    const t0 = performance.now();
    const s = await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, sthBytes);
    signTimes.push(performance.now() - t0);
    const t1 = performance.now();
    const ok = await subtle.verify({ name: 'Ed25519' }, keyPair.publicKey, s, sthBytes);
    verifyTimes.push(performance.now() - t1);
    if (!ok) throw new Error('Benchmark verify failed');
  }

  const scaleBenchmarks = [];
  for (const n of [16, 32, 64, 256, 1024, 4096]) {
    const payloads = Array.from({ length: n }, (_, i) =>
      encoder.encode(`agent-output-${n}-${i}|sha256:${LIVE_AGENT_OUTPUTS[i % 32].sha256}`)
    );
    const tH0 = performance.now();
    const leaves = await Promise.all(payloads.map((p) => hashLeaf(p)));
    const hMs = performance.now() - tH0;

    const tM0 = performance.now();
    const root = await merkleRoot(leaves);
    const mMs = performance.now() - tM0;

    const mid = Math.floor(n / 2);
    const tP0 = performance.now();
    const prf = await buildInclusionProof(leaves, mid);
    const pBuildMs = performance.now() - tP0;

    const tV0 = performance.now();
    const pOk = await verifyInclusionProof(payloads[mid], prf, root);
    const pVerMs = performance.now() - tV0;
    if (!pOk) throw new Error(`Scale benchmark verify failed at N=${n}`);

    scaleBenchmarks.push({
      leaves_n: n,
      proof_depth: prf.length,
      leaf_hash_ms: Number(hMs.toFixed(4)),
      merkle_build_ms: Number(mMs.toFixed(4)),
      proof_build_ms: Number(pBuildMs.toFixed(4)),
      proof_verify_ms: Number(pVerMs.toFixed(4)),
      total_hash_plus_tree_ms: Number((hMs + mMs).toFixed(4)),
      throughput_leaves_per_sec: Math.round(n / ((hMs + mMs) / 1000)),
    });
  }

  const report = {
    paket_kodu: paketKodu,
    runtime: { node: process.version, api: 'node:crypto webcrypto.subtle' },
    generated_at_utc: generatedAtUtc,
    ed25519_key: {
      public_key_hex: toHex(rawPub),
      public_key_bytes: rawPub.length,
      jwk_thumbprint_sha256_hex: jwkThumbprintHex,
      single_keygen_ms: Number(keygenMs.toFixed(4)),
    },
    live_agent_merkle_tree: {
      source: 'PG17 public.alplab_cikti_arsiv (32 latest rows, 2026-11-30 10:26-10:29 UTC)',
      leaf_count: canonicalPayloads.length,
      root_sha256_hex: toHex(root32),
      leaf_hash_ms: Number(leafHashMs.toFixed(4)),
      tree_build_ms: Number(treeBuildMs.toFixed(4)),
      inclusion_proofs_verified: `${inclPass}/${canonicalPayloads.length}`,
      inclusion_verify_stats: stats(inclLatencies),
      consistency_proof_16_to_32_pass: cons16_32_ok,
      consistency_proof_19_to_32_pass: cons19_32_ok,
    },
    signed_tree_head: {
      sth_payload: sthString,
      signature_hex: toHex(signature),
      signature_bytes: signature.length,
      canonical_s_lt_L: canonicalSOk,
      webcrypto_verify_pass: verifyOk,
      sign_ms: Number(signMs.toFixed(4)),
      verify_ms: Number(verifyMs.toFixed(4)),
    },
    adversarial_redteam: {
      atk1_leaf_bitflip_rejected: atk1Rejected,
      atk2_sibling_bitflip_rejected: atk2Rejected,
      atk3_sig_bitflip_rejected: atk3Rejected,
      atk4_malleable_s_plus_L_canonical_rejected: atk4CanonicalRejected,
      atk4_malleable_s_plus_L_webcrypto_rejected: atk4WebCryptoRejected,
      atk5_rfc6962_second_preimage_rejected: atk5Rejected,
      atk6_wrong_pubkey_rejected: atk6Rejected,
      atk7_tampered_consistency_rejected: atk7Rejected,
      all_passed:
        atk1Rejected &&
        atk2Rejected &&
        atk3Rejected &&
        atk4CanonicalRejected &&
        atk4WebCryptoRejected &&
        atk5Rejected &&
        atk6Rejected &&
        atk7Rejected,
    },
    benchmarks: {
      ed25519_keygen_50x: stats(keygenTimes),
      ed25519_sign_200x: stats(signTimes),
      ed25519_verify_200x: stats(verifyTimes),
      merkle_scaling: scaleBenchmarks,
    },
  };

  console.log(JSON.stringify(report, null, 2));
  if (!verifyOk || !canonicalSOk || inclPass !== 32 || !cons16_32_ok || !cons19_32_ok || !report.adversarial_redteam.all_passed) {
    process.exit(1);
  }
}

run().catch((err) => {
  console.error(err);
  process.exit(1);
});
