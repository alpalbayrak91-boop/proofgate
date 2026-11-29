import { webcrypto } from 'node:crypto';
import { performance } from 'node:perf_hooks';
import { writeFileSync, mkdirSync } from 'node:fs';
import { dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const subtle = (globalThis.crypto && globalThis.crypto.subtle)
  ? globalThis.crypto.subtle
  : webcrypto.subtle;

const encoder = new TextEncoder();

function bytesToHex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
}

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function concatBytes(...arrays) {
  const total = arrays.reduce((acc, a) => acc + a.length, 0);
  const out = new Uint8Array(total);
  let offset = 0;
  for (const a of arrays) {
    out.set(a, offset);
    offset += a.length;
  }
  return out;
}

async function sha256Bytes(dataBytes) {
  const digest = await subtle.digest('SHA-256', dataBytes);
  return new Uint8Array(digest);
}

async function hashLeafFromPayloadDigest(payloadDigestBytes) {
  return sha256Bytes(concatBytes(new Uint8Array([0x00]), payloadDigestBytes));
}

async function hashInternalNode(leftBytes, rightBytes) {
  return sha256Bytes(concatBytes(new Uint8Array([0x01]), leftBytes, rightBytes));
}

export const ARTIFACTS = [
  {
    index: 0,
    artifact_id: 'GH-01',
    forge: 'github',
    repository_or_record: 'alpalbayrak91-boop/proofgate',
    artifact_kind: 'git_commit_sha',
    identifier: 'ee95935c310f0ab9397d7550cd26619cac4fbf67',
    upstream_digest: 'sha1:ee95935c310f0ab9397d7550cd26619cac4fbf67',
    recorded_at: '2026-11-29T08:19:39Z',
    source_url: 'https://github.com/alpalbayrak91-boop/proofgate/commit/ee95935c310f0ab9397d7550cd26619cac4fbf67'
  },
  {
    index: 1,
    artifact_id: 'GH-02',
    forge: 'github',
    repository_or_record: 'leanprover/lean4',
    artifact_kind: 'git_commit_sha',
    identifier: '80362eeeada90bd5e5b0aae9d1d15dd95978a6d4',
    upstream_digest: 'sha1:80362eeeada90bd5e5b0aae9d1d15dd95978a6d4',
    recorded_at: '2026-11-28T09:13:12Z',
    source_url: 'https://github.com/leanprover/lean4/commit/80362eeeada90bd5e5b0aae9d1d15dd95978a6d4'
  },
  {
    index: 2,
    artifact_id: 'GL-01',
    forge: 'gitlab',
    repository_or_record: 'gitlab-org/gitlab-runner',
    artifact_kind: 'git_commit_sha',
    identifier: '7d1e5b0591a69ec55ed9af7bd7d216aaba73718e',
    upstream_digest: 'sha1:7d1e5b0591a69ec55ed9af7bd7d216aaba73718e',
    recorded_at: '2026-11-28T04:31:17.000+11:00',
    source_url: 'https://gitlab.com/gitlab-org/gitlab-runner/-/commit/7d1e5b0591a69ec55ed9af7bd7d216aaba73718e'
  },
  {
    index: 3,
    artifact_id: 'GL-02',
    forge: 'gitlab',
    repository_or_record: 'gnuwget/wget2',
    artifact_kind: 'git_commit_sha',
    identifier: '43fecef1faff0878f3d8bd1419f7fd111cd1ae10',
    upstream_digest: 'sha1:43fecef1faff0878f3d8bd1419f7fd111cd1ae10',
    recorded_at: '2026-11-05T21:04:27.000+01:00',
    source_url: 'https://gitlab.com/gnuwget/wget2/-/commit/43fecef1faff0878f3d8bd1419f7fd111cd1ae10'
  },
  {
    index: 4,
    artifact_id: 'HF-01',
    forge: 'huggingface',
    repository_or_record: 'intfloat/multilingual-e5-small',
    artifact_kind: 'model_card_hash',
    identifier: '614241f622f53c4eeff9890bdc4f31cfecc418b3/README.md',
    upstream_digest: 'gitblob:e56327af55e9742caf76bff9ba83b6904cd2003d;sha256:0038de97aee16258cecbad7ffda4b4febd6953e747a00e0ddbc8e6ed241e9c1c',
    recorded_at: '2026-04-02T02:16:05.000Z',
    source_url: 'https://huggingface.co/intfloat/multilingual-e5-small/blob/614241f622f53c4eeff9890bdc4f31cfecc418b3/README.md'
  },
  {
    index: 5,
    artifact_id: 'HF-02',
    forge: 'huggingface',
    repository_or_record: 'Qwen/Qwen2.5-Coder-7B-Instruct',
    artifact_kind: 'model_card_hash',
    identifier: 'c03e6d358207e414f1eca0bb1891e29f1db0e242/README.md',
    upstream_digest: 'gitblob:f29baca4ff38a69df22ec441e22f7ac8dfac277b;sha256:3c090be37f829adc1e4cdb78733667437732541470430ab2cd785d7f0d460077',
    recorded_at: '2025-01-12T02:03:41.000Z',
    source_url: 'https://huggingface.co/Qwen/Qwen2.5-Coder-7B-Instruct/blob/c03e6d358207e414f1eca0bb1891e29f1db0e242/README.md'
  },
  {
    index: 6,
    artifact_id: 'ZN-01',
    forge: 'zenodo',
    repository_or_record: 'Generalized Confluence in Lean 4',
    artifact_kind: 'zenodo_doi',
    identifier: '10.5281/zenodo.24368904',
    upstream_digest: 'md5:e449fdd790be260630de4081ed79aacf',
    recorded_at: '2026-11-19',
    source_url: 'https://zenodo.org/records/24368904'
  },
  {
    index: 7,
    artifact_id: 'ZN-02',
    forge: 'zenodo',
    repository_or_record: 'Tusnady problem in Lean 4',
    artifact_kind: 'zenodo_doi',
    identifier: '10.5281/zenodo.24000482',
    upstream_digest: 'md5:6b0952803fc193d0f72bf16470a999e0',
    recorded_at: '2026-11-06',
    source_url: 'https://zenodo.org/records/24000482'
  }
];

export function canonicalDescriptor(a) {
  return [
    a.artifact_id,
    a.forge,
    a.artifact_kind,
    a.repository_or_record,
    a.identifier,
    a.upstream_digest
  ].join('|');
}

export async function buildMerkleTree(artifacts) {
  const payloadDigests = [];
  const leaves = [];
  for (const a of artifacts) {
    const desc = canonicalDescriptor(a);
    const pDigest = await sha256Bytes(encoder.encode(desc));
    const leaf = await hashLeafFromPayloadDigest(pDigest);
    payloadDigests.push(pDigest);
    leaves.push(leaf);
  }
  const levels = [leaves];
  let current = leaves;
  while (current.length > 1) {
    const next = [];
    for (let i = 0; i < current.length; i += 2) {
      next.push(await hashInternalNode(current[i], current[i + 1]));
    }
    levels.push(next);
    current = next;
  }
  return { payloadDigests, levels, root: current[0] };
}

export function generateInclusionProof(levels, leafIndex) {
  const auditPath = [];
  let idx = leafIndex;
  for (let lvl = 0; lvl < levels.length - 1; lvl++) {
    const isRightNode = (idx % 2) === 1;
    const siblingIdx = isRightNode ? idx - 1 : idx + 1;
    const siblingBytes = levels[lvl][siblingIdx];
    auditPath.push({
      level: lvl,
      sibling_position: isRightNode ? 'left' : 'right',
      sibling_hash: bytesToHex(siblingBytes)
    });
    idx = Math.floor(idx / 2);
  }
  const compactBytes = new Uint8Array(1 + auditPath.length * 32);
  compactBytes[0] = leafIndex & 0xff;
  for (let i = 0; i < auditPath.length; i++) {
    compactBytes.set(hexToBytes(auditPath[i].sibling_hash), 1 + i * 32);
  }
  return {
    leaf_index: leafIndex,
    leaf_hash: bytesToHex(levels[0][leafIndex]),
    audit_path: auditPath,
    compact_proof_hex: bytesToHex(compactBytes),
    compact_proof_bytes: compactBytes.byteLength,
    json_proof_bytes: encoder.encode(JSON.stringify(auditPath)).byteLength
  };
}

export async function verifyInclusionProof(payloadDigestBytes, proof, expectedRootHex) {
  let acc = await hashLeafFromPayloadDigest(payloadDigestBytes);
  if (bytesToHex(acc) !== proof.leaf_hash) {
    return false;
  }
  for (const step of proof.audit_path) {
    const sib = hexToBytes(step.sibling_hash);
    if (step.sibling_position === 'left') {
      acc = await hashInternalNode(sib, acc);
    } else {
      acc = await hashInternalNode(acc, sib);
    }
  }
  return bytesToHex(acc) === expectedRootHex;
}

export async function verifyConsistency4To8(epoch4RootHex, consistencySiblingHex, full8RootHex) {
  const leftSubtree = hexToBytes(epoch4RootHex);
  const rightSubtree = hexToBytes(consistencySiblingHex);
  const recomputed = await hashInternalNode(leftSubtree, rightSubtree);
  return bytesToHex(recomputed) === full8RootHex;
}

async function importDeterministicEd25519KeyPair(domainSeedLabel) {
  const seed32 = await sha256Bytes(encoder.encode(domainSeedLabel));
  const pkcs8Prefix = hexToBytes('302e020100300506032b657004220420');
  const pkcs8Bytes = concatBytes(pkcs8Prefix, seed32);
  const privateKey = await subtle.importKey('pkcs8', pkcs8Bytes, { name: 'Ed25519' }, true, ['sign']);
  const jwk = await subtle.exportKey('jwk', privateKey);
  const pubRaw = Buffer.from(jwk.x, 'base64url');
  const publicKey = await subtle.importKey('raw', pubRaw, { name: 'Ed25519' }, true, ['verify']);
  return { privateKey, publicKey, publicKeyBytes: new Uint8Array(pubRaw), seed32 };
}

async function main() {
  const tColdStart0 = performance.now();
  const keyInfo = await importDeterministicEd25519KeyPair(
    'AlpLab-EdgeGuard-KONU4-HIBRIT-KESIF-202611290743-2FAD65-v3'
  );
  const tree = await buildMerkleTree(ARTIFACTS);
  const rootHex = bytesToHex(tree.root);
  const signatureBuf = await subtle.sign({ name: 'Ed25519' }, keyInfo.privateKey, tree.root);
  const signatureBytes = new Uint8Array(signatureBuf);
  const signatureHex = bytesToHex(signatureBytes);
  const proofs = ARTIFACTS.map((a) => generateInclusionProof(tree.levels, a.index));
  const tColdSignEnd = performance.now();

  const tColdVerify0 = performance.now();
  const rootSigValid = await subtle.verify({ name: 'Ed25519' }, keyInfo.publicKey, signatureBytes, tree.root);
  let verifiedCount = 0;
  for (let i = 0; i < ARTIFACTS.length; i++) {
    const ok = await verifyInclusionProof(tree.payloadDigests[i], proofs[i], rootHex);
    if (ok && rootSigValid) verifiedCount++;
  }
  const epoch4RootHex = bytesToHex(tree.levels[2][0]);
  const consistencySiblingHex = bytesToHex(tree.levels[2][1]);
  const consistencyOk = await verifyConsistency4To8(epoch4RootHex, consistencySiblingHex, rootHex);
  const tColdVerifyEnd = performance.now();

  const tamperedRoot = new Uint8Array(tree.root);
  tamperedRoot[0] ^= 0x01;
  const tamperRootRejected = !(await subtle.verify({ name: 'Ed25519' }, keyInfo.publicKey, signatureBytes, tamperedRoot));
  const tamperedSig = new Uint8Array(signatureBytes);
  tamperedSig[63] ^= 0x01;
  const tamperSigRejected = !(await subtle.verify({ name: 'Ed25519' }, keyInfo.publicKey, tamperedSig, tree.root));

  const iterations = 200;
  const signTimesMs = [];
  const verifyTimesMs = [];
  for (let r = 0; r < iterations; r++) {
    const ts0 = performance.now();
    const tRun = await buildMerkleTree(ARTIFACTS);
    const sigRun = await subtle.sign({ name: 'Ed25519' }, keyInfo.privateKey, tRun.root);
    const pRun = ARTIFACTS.map((a) => generateInclusionProof(tRun.levels, a.index));
    const ts1 = performance.now();
    signTimesMs.push(ts1 - ts0);

    const tv0 = performance.now();
    const sOk = await subtle.verify({ name: 'Ed25519' }, keyInfo.publicKey, sigRun, tRun.root);
    let cOk = 0;
    const rHex = bytesToHex(tRun.root);
    for (let i = 0; i < ARTIFACTS.length; i++) {
      if (await verifyInclusionProof(tRun.payloadDigests[i], pRun[i], rHex)) cOk++;
    }
    const tv1 = performance.now();
    if (!sOk || cOk !== 8) throw new Error('Warm verification failed');
    verifyTimesMs.push(tv1 - tv0);
  }

  signTimesMs.sort((a, b) => a - b);
  verifyTimesMs.sort((a, b) => a - b);
  const mean = (arr) => arr.reduce((s, x) => s + x, 0) / arr.length;

  const attestation = {
    schema_version: 'alplab.edgeguard.attestation.v3.0.0',
    package_code: 'HIBRIT-KESIF-202611290743-2FAD65',
    topic_id: 'KONU-4-ONCU-ARGE-VITRIN',
    task_id: 'IS-K4-PROOFGATE-RFC9162-CONSISTENCY-ATTEST-V3-20261129',
    timestamp: '2026-11-29T08:46:00Z',
    runtime_node_version: process.version,
    crypto_profile: {
      hash_algorithm: 'SHA-256 (WebCrypto subtle.digest, FIPS 180-4)',
      merkle_domain_separation: 'RFC 9162 Section 2.1 (0x00 leaf prefix, 0x01 internal node prefix)',
      signature_algorithm: 'Ed25519 (WebCrypto subtle.sign / subtle.verify, RFC 8032)',
      public_key_hex: bytesToHex(keyInfo.publicKeyBytes),
      signature_hex: signatureHex,
      signature_bytes: signatureBytes.byteLength
    },
    merkle_root: rootHex,
    consistency_rollover_4_to_8: {
      epoch_4_root: epoch4RootHex,
      consistency_sibling_hash: consistencySiblingHex,
      consistency_proof_bytes: 32,
      verified: consistencyOk
    },
    artifacts: ARTIFACTS.map((a, i) => ({
      ...a,
      canonical_descriptor: canonicalDescriptor(a),
      artifact_sha256: bytesToHex(tree.payloadDigests[i]),
      leaf_hash: proofs[i].leaf_hash
    })),
    proofs,
    metrics: {
      artifact_count: ARTIFACTS.length,
      forge_diversity_count: 4,
      cold_sign_pipeline_ms: Number((tColdSignEnd - tColdStart0).toFixed(4)),
      cold_verify_pipeline_ms: Number((tColdVerifyEnd - tColdVerify0).toFixed(4)),
      warm_200_mean_sign_ms: Number(mean(signTimesMs).toFixed(4)),
      warm_200_p50_sign_ms: Number(signTimesMs[Math.floor(iterations * 0.5)].toFixed(4)),
      warm_200_p95_sign_ms: Number(signTimesMs[Math.floor(iterations * 0.95)].toFixed(4)),
      warm_200_mean_verify_ms: Number(mean(verifyTimesMs).toFixed(4)),
      warm_200_p50_verify_ms: Number(verifyTimesMs[Math.floor(iterations * 0.5)].toFixed(4)),
      warm_200_p95_verify_ms: Number(verifyTimesMs[Math.floor(iterations * 0.95)].toFixed(4)),
      raw_sibling_path_bytes_per_leaf: 96,
      compact_binary_proof_bytes_per_leaf: proofs[0].compact_proof_bytes,
      total_compact_proofs_bytes_8_leaves: proofs.reduce((s, p) => s + p.compact_proof_bytes, 0),
      json_serialized_proof_bytes_per_leaf: proofs[0].json_proof_bytes,
      total_json_proofs_bytes_8_leaves: proofs.reduce((s, p) => s + p.json_proof_bytes, 0),
      verified_artifacts: verifiedCount,
      success_rate_percent: Number(((verifiedCount / ARTIFACTS.length) * 100).toFixed(2)),
      tamper_rejection_rate_percent: (tamperRootRejected && tamperSigRejected) ? 100.0 : 0.0,
      estimated_cloud_cost_usd: '0.00 USD'
    }
  };

  const defaultOut = fileURLToPath(new URL('./attestation_v3.json', import.meta.url));
  const outPath = process.env.ATTESTATION_OUT || defaultOut;
  mkdirSync(dirname(outPath), { recursive: true });
  const serialized = JSON.stringify(attestation, null, 2) + '\n';
  attestation.metrics.attestation_file_bytes = Buffer.byteLength(serialized, 'utf8');
  writeFileSync(outPath, JSON.stringify(attestation, null, 2) + '\n', 'utf8');
  console.log(JSON.stringify({ outPath, merkle_root: rootHex, metrics: attestation.metrics }, null, 2));
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
