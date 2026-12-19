// SPDX-License-Identifier: MIT
/**
 * WebCrypto Ed25519 + SHA-256 Agent Metadata + RFC 6962 Merkle Tree + Trust=0 Benchmark
 * Paket: HIBRIT-KESIF-202612010435-552FC3 | Konu: KONU-4-ONCU-ARGE-VITRIN | Hesap: keremp309
 * Zero external dependencies; pure Node.js WebCrypto API (node:crypto webcrypto.subtle).
 */

import { webcrypto } from 'node:crypto';
import { performance } from 'node:perf_hooks';

const subtle = webcrypto.subtle;
const encoder = new TextEncoder();

export const LEAF_PREFIX = new Uint8Array([0x00]);
export const NODE_PREFIX = new Uint8Array([0x01]);

export const LIVE_AGENT_METADATA = [
  { paket_kodu: '02530840-e225-4208-a2c9-2ed4ac1b73dc', kip: 'claude_sohbet', sha256: 'f0c698f619ae77f21c00495aeffd3c46b31782abf1c63ebd83507aa254918f36', karakter: 425, eklendi_ts: '2026-12-01 05:27:39.030917+00' },
  { paket_kodu: 'bd9b70b6-19d0-4ad5-ab98-ecbe7e382cee', kip: 'agy_sohbet', sha256: 'cfd5b4a959f704008dabc4da01797e834a56ef1baf83483f40012085efe7d4ec', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.97456+00' },
  { paket_kodu: '4c76d1c1-c521-4d7e-89a6-dd7b45b0ba49', kip: 'agy_sohbet', sha256: '587974601c45cc6a528ff10619d840d00d627cf8f6928af834fd82e527548a35', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.948833+00' },
  { paket_kodu: '58d40598-58d8-4222-b00e-78a1967e8e95', kip: 'agy_sohbet', sha256: 'b35ae1b79e04a4f04a68c6cdf7c5c9fac80e7e039c9942cbaf1d206d1fac418d', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.923085+00' },
  { paket_kodu: '33c942a1-4f6b-43a2-86cd-eac3125e8d09', kip: 'agy_sohbet', sha256: '830e39574bda46545bfd819a96ce2512288c5e6f08f45741df377437514d60f6', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.898071+00' },
  { paket_kodu: '09f0e4f4-6c20-4e5a-ad06-bc5a375227b9', kip: 'agy_sohbet', sha256: '42e2cd1776bc7e839bca752ae2742556597648394eed7cbc325130f11fd83c70', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.871054+00' },
  { paket_kodu: '0eb4c1b0-df4a-475f-8905-d1d03d286212', kip: 'agy_sohbet', sha256: '096c14309aca6722ef20a00d1e951633e3cab98b7eba6390f95c7eb3e56cc8ce', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.84389+00' },
  { paket_kodu: 'ce89edfa-95da-45fd-9b86-ebbdffafd72b', kip: 'agy_sohbet', sha256: 'b474715e5a76dde7a0c6eaf65430ee85965ab269a16b8ea7057e2b7850a0e24a', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.818358+00' },
  { paket_kodu: '435c34fa-06f0-42ae-8a81-af04187592af', kip: 'agy_sohbet', sha256: '03a0a006e030df0094f5728c5eff41c2d01d67c2514b12cf660a3b2566565c1b', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.786747+00' },
  { paket_kodu: 'e264eb27-b178-41ae-938f-8f589f6a97c7', kip: 'agy_sohbet', sha256: '926e69dcbecb9e5561eee37d60bd87dd0d5628d4abc2f4452b93197b2c743704', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.766101+00' },
  { paket_kodu: '887fb890-ef56-492c-aae7-1445966d4716', kip: 'agy_sohbet', sha256: '174bf63e988b5cb0df7c3ccd59e43c9a44c0d1cdb48503423758c0a4698a4a58', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.744345+00' },
  { paket_kodu: '492b37da-1dad-4afa-9936-230a157afae2', kip: 'agy_sohbet', sha256: '6c58e26e87c276df1d64577f8132dbed7e9e3c286826885b08940247eb78d8b0', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.716243+00' },
  { paket_kodu: '93ca263c-7776-4268-8117-6b0e2bf4a05b', kip: 'agy_sohbet', sha256: 'c55462fd217e55303b751ce9e9053be1b61dd42517e66647a3951fcb1dc9dfe1', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.686506+00' },
  { paket_kodu: '33c197fc-0a25-49a7-a4cd-0e693ba9a11b', kip: 'agy_sohbet', sha256: '23d56f59924122462fdcb1d951b076ecd64c3f1c99173272c99688f841bfd486', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.658561+00' },
  { paket_kodu: '2d5af2f1-d134-4d7c-8c49-83a5425c4e09', kip: 'agy_sohbet', sha256: 'be7b99e5edc2ee00b12967dc3e3495977d111c7ff826045575b6919a446d44d8', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.634418+00' },
  { paket_kodu: 'af9bfd8c-60f1-47df-92a5-ae70ca90cbcb', kip: 'agy_sohbet', sha256: '3beef4be8b06c34f2c1df6c4733e847278a3a0a61f28874198ebdfa3f688e08a', karakter: 4144, eklendi_ts: '2026-12-01 05:27:38.607507+00' }
];

export function toHex(bytes) {
  return Buffer.from(bytes).toString('hex');
}

export function concatBytes(a, b, c) {
  const len = a.length + b.length + (c ? c.length : 0);
  const out = new Uint8Array(len);
  out.set(a, 0);
  out.set(b, a.length);
  if (c) out.set(c, a.length + b.length);
  return out;
}

export function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

export function canonicalJson(value) {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return '[' + value.map(canonicalJson).join(',') + ']';
  }
  const keys = Object.keys(value).sort();
  return '{' + keys.map((k) => JSON.stringify(k) + ':' + canonicalJson(value[k])).join(',') + '}';
}

export async function sha256Bytes(bytes) {
  const buf = await subtle.digest('SHA-256', bytes);
  return new Uint8Array(buf);
}

export async function generateEd25519KeyPair() {
  const t0 = performance.now();
  const keyPair = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const t1 = performance.now();
  const rawPub = new Uint8Array(await subtle.exportKey('raw', keyPair.publicKey));
  const jwkPub = await subtle.exportKey('jwk', keyPair.publicKey);
  const thumbInput = encoder.encode(canonicalJson({ crv: jwkPub.crv, kty: jwkPub.kty, x: jwkPub.x }));
  const jwkThumbprint = toHex(await sha256Bytes(thumbInput));
  return {
    keyPair,
    publicKeyHex: toHex(rawPub),
    publicKeyBytes: rawPub,
    jwkThumbprint,
    keygenMs: t1 - t0
  };
}

export async function hashAgentMetadata(record) {
  const canonical = canonicalJson(record);
  const utf8 = encoder.encode(canonical);
  const rawDigest = await sha256Bytes(utf8);
  const leafDigest = await sha256Bytes(concatBytes(LEAF_PREFIX, utf8));
  return {
    canonical,
    rawDigest,
    rawDigestHex: toHex(rawDigest),
    leafDigest,
    leafDigestHex: toHex(leafDigest)
  };
}

export async function buildMerkleTree(leafDigests) {
  if (!leafDigests || leafDigests.length === 0) {
    throw new Error('Cannot build Merkle tree with zero leaves (trust=0 fail-closed)');
  }
  const levels = [leafDigests.map((d) => new Uint8Array(d))];
  while (levels[levels.length - 1].length > 1) {
    const cur = levels[levels.length - 1];
    const next = [];
    for (let i = 0; i < cur.length; i += 2) {
      if (i + 1 < cur.length) {
        const combined = concatBytes(NODE_PREFIX, cur[i], cur[i + 1]);
        next.push(await sha256Bytes(combined));
      } else {
        next.push(cur[i]);
      }
    }
    levels.push(next);
  }
  const root = levels[levels.length - 1][0];
  return { levels, root, rootHex: toHex(root), depth: levels.length - 1, leafCount: leafDigests.length };
}

export function getAuditPath(tree, leafIndex) {
  const path = [];
  let idx = leafIndex;
  for (let lvl = 0; lvl < tree.levels.length - 1; lvl += 1) {
    const nodes = tree.levels[lvl];
    const isRight = idx % 2 === 1;
    const siblingIdx = isRight ? idx - 1 : idx + 1;
    if (siblingIdx < nodes.length) {
      path.push({ side: isRight ? 'left' : 'right', sibling: new Uint8Array(nodes[siblingIdx]) });
    }
    idx = Math.floor(idx / 2);
  }
  return path;
}

export async function evalAuditPath(leafDigest, auditPath) {
  let acc = new Uint8Array(leafDigest);
  for (const step of auditPath) {
    const combined = step.side === 'left'
      ? concatBytes(NODE_PREFIX, step.sibling, acc)
      : concatBytes(NODE_PREFIX, acc, step.sibling);
    acc = await sha256Bytes(combined);
  }
  return acc;
}

export async function signMerkleRoot(privateKey, rootBytes) {
  const sigBuf = await subtle.sign('Ed25519', privateKey, rootBytes);
  return new Uint8Array(sigBuf);
}

export async function verifyTrustZeroAttestation(params) {
  if (!params || typeof params !== 'object') return false;
  const { publicKey, rootBytes, signature, leafDigest, auditPath, leafCount } = params;
  if (typeof leafCount !== 'number' || !Number.isSafeInteger(leafCount) || leafCount <= 0) return false;
  if (!(rootBytes instanceof Uint8Array) || rootBytes.length !== 32) return false;
  if (!(signature instanceof Uint8Array) || signature.length !== 64) return false;
  if (!(leafDigest instanceof Uint8Array) || leafDigest.length !== 32) return false;
  if (!Array.isArray(auditPath)) return false;
  if (leafCount === 1) {
    if (auditPath.length !== 0) return false;
  } else {
    const maxDepth = Math.ceil(Math.log2(leafCount));
    if (auditPath.length === 0 || auditPath.length > maxDepth) return false;
  }
  for (const step of auditPath) {
    if (
      !step ||
      typeof step !== 'object' ||
      (step.side !== 'left' && step.side !== 'right') ||
      !(step.sibling instanceof Uint8Array) ||
      step.sibling.length !== 32
    ) {
      return false;
    }
  }
  const computedRoot = await evalAuditPath(leafDigest, auditPath);
  const merkleOk = bytesEqual(computedRoot, rootBytes);
  if (!merkleOk) return false;
  try {
    return Boolean(await subtle.verify('Ed25519', publicKey, signature, rootBytes));
  } catch {
    return false;
  }
}

function summarizeLatencies(samples) {
  const sorted = [...samples].sort((a, b) => a - b);
  const n = sorted.length;
  const sum = sorted.reduce((acc, v) => acc + v, 0);
  const pct = (p) => sorted[Math.min(n - 1, Math.floor((p / 100) * n))];
  return {
    iterations: n,
    totalMs: Number(sum.toFixed(4)),
    minMs: Number(sorted[0].toFixed(4)),
    meanMs: Number((sum / n).toFixed(4)),
    p50Ms: Number(pct(50).toFixed(4)),
    p95Ms: Number(pct(95).toFixed(4)),
    p99Ms: Number(pct(99).toFixed(4)),
    maxMs: Number(sorted[n - 1].toFixed(4))
  };
}

export async function runBenchmark(iterations = 1000) {
  const primary = await generateEd25519KeyPair();
  const rogue = await generateEd25519KeyPair();

  const hashedRecords = await Promise.all(LIVE_AGENT_METADATA.map(hashAgentMetadata));
  const leafDigests = hashedRecords.map((r) => r.leafDigest);
  const baseTree = await buildMerkleTree(leafDigests);
  const baseSig = await signMerkleRoot(primary.keyPair.privateKey, baseTree.root);

  const fullCycleSamples = [];
  const signSamples = [];
  const verifySamples = [];
  let validPassed = 0;

  for (let i = 0; i < iterations; i += 1) {
    const leafIdx = i % LIVE_AGENT_METADATA.length;
    const tStart = performance.now();

    const iterHashed = await hashAgentMetadata(LIVE_AGENT_METADATA[leafIdx]);
    const iterLeaves = leafDigests.slice();
    iterLeaves[leafIdx] = iterHashed.leafDigest;
    const tree = await buildMerkleTree(iterLeaves);
    const auditPath = getAuditPath(tree, leafIdx);

    const tSign0 = performance.now();
    const sig = await signMerkleRoot(primary.keyPair.privateKey, tree.root);
    const tSign1 = performance.now();

    const tVer0 = performance.now();
    const ok = await verifyTrustZeroAttestation({
      publicKey: primary.keyPair.publicKey,
      rootBytes: tree.root,
      signature: sig,
      leafDigest: iterHashed.leafDigest,
      auditPath,
      leafCount: tree.leafCount
    });
    const tVer1 = performance.now();

    if (ok) validPassed += 1;
    signSamples.push(tSign1 - tSign0);
    verifySamples.push(tVer1 - tVer0);
    fullCycleSamples.push(tVer1 - tStart);
  }

  let tamperedMetadataRejected = 0;
  let tamperedPathRejected = 0;
  let forgedSigRejected = 0;
  let wrongKeyRejected = 0;

  const basePaths = LIVE_AGENT_METADATA.map((_, idx) => getAuditPath(baseTree, idx));

  const tAdv0 = performance.now();
  for (let i = 0; i < iterations; i += 1) {
    const idx = i % LIVE_AGENT_METADATA.length;
    const auditPath = basePaths[idx];

    const mutatedRec = { ...LIVE_AGENT_METADATA[idx], karakter: LIVE_AGENT_METADATA[idx].karakter + 1 + (i % 7) };
    const mutatedLeaf = (await hashAgentMetadata(mutatedRec)).leafDigest;
    const okA = await verifyTrustZeroAttestation({
      publicKey: primary.keyPair.publicKey,
      rootBytes: baseTree.root,
      signature: baseSig,
      leafDigest: mutatedLeaf,
      auditPath,
      leafCount: baseTree.leafCount
    });
    if (!okA) tamperedMetadataRejected += 1;

    const badPath = auditPath.map((s, j) => {
      const copy = new Uint8Array(s.sibling);
      if (j === (i % auditPath.length)) copy[i % 32] ^= 0x01;
      return { side: s.side, sibling: copy };
    });
    const okB = await verifyTrustZeroAttestation({
      publicKey: primary.keyPair.publicKey,
      rootBytes: baseTree.root,
      signature: baseSig,
      leafDigest: leafDigests[idx],
      auditPath: badPath,
      leafCount: baseTree.leafCount
    });
    if (!okB) tamperedPathRejected += 1;

    const badSig = new Uint8Array(baseSig);
    badSig[i % 64] ^= 0x80;
    const okC = await verifyTrustZeroAttestation({
      publicKey: primary.keyPair.publicKey,
      rootBytes: baseTree.root,
      signature: badSig,
      leafDigest: leafDigests[idx],
      auditPath,
      leafCount: baseTree.leafCount
    });
    if (!okC) forgedSigRejected += 1;

    const okD = await verifyTrustZeroAttestation({
      publicKey: rogue.keyPair.publicKey,
      rootBytes: baseTree.root,
      signature: baseSig,
      leafDigest: leafDigests[idx],
      auditPath,
      leafCount: baseTree.leafCount
    });
    if (!okD) wrongKeyRejected += 1;
  }
  const tAdv1 = performance.now();

  return {
    paket_kodu: 'HIBRIT-KESIF-202612010435-552FC3',
    node_version: process.version,
    ed25519_public_key_hex: primary.publicKeyHex,
    ed25519_jwk_thumbprint_sha256: primary.jwkThumbprint,
    keygen_ms: Number(primary.keygenMs.toFixed(4)),
    leaf_count: baseTree.leafCount,
    merkle_depth: baseTree.depth,
    merkle_root_sha256_hex: baseTree.rootHex,
    merkle_root_ed25519_sig_hex: toHex(baseSig),
    sample_leaf0_raw_sha256: hashedRecords[0].rawDigestHex,
    sample_leaf0_rfc6962_sha256: hashedRecords[0].leafDigestHex,
    benchmark_valid: {
      passed: validPassed,
      iterations,
      false_reject_rate: Number(((iterations - validPassed) / iterations).toFixed(6)),
      full_cycle: summarizeLatencies(fullCycleSamples),
      ed25519_sign: summarizeLatencies(signSamples),
      trust0_verify: summarizeLatencies(verifySamples)
    },
    benchmark_adversarial: {
      iterations_per_vector: iterations,
      total_checks: iterations * 4,
      total_ms: Number((tAdv1 - tAdv0).toFixed(4)),
      tampered_metadata_rejected: tamperedMetadataRejected,
      tampered_merkle_path_rejected: tamperedPathRejected,
      forged_ed25519_sig_rejected: forgedSigRejected,
      wrong_pubkey_rejected: wrongKeyRejected,
      false_accept_rate: Number(
        (((iterations * 4) - (tamperedMetadataRejected + tamperedPathRejected + forgedSigRejected + wrongKeyRejected)) / (iterations * 4)).toFixed(6)
      )
    }
  };
}

if (import.meta.url === 'file://' + process.argv[1]) {
  const iterArg = process.argv.find((a) => a.startsWith('--iterations='));
  const iterations = iterArg ? Number(iterArg.split('=')[1]) : 1000;
  const result = await runBenchmark(iterations);
  console.log(JSON.stringify(result, null, 2));
}
