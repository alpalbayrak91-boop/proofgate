import fs from "node:fs";
import path from "node:path";
import { webcrypto } from "node:crypto";
import { performance } from "node:perf_hooks";

const subtle = (globalThis.crypto && globalThis.crypto.subtle)
  ? globalThis.crypto.subtle
  : webcrypto.subtle;
const encoder = new TextEncoder();

const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;

const ARTIFACTS = [
  {
    index: 0,
    id: "GH-01-VENDI-SCORE",
    ecosystem: "github",
    artifact_type: "commit_sha",
    name: "vertaix/Vendi-Score",
    locator: "ff1dfdbe6356b98a6087540f215b9a9db6db7c11",
    published_at: "2025-07-27T11:18:24Z",
    source_url: "https://github.com/vertaix/Vendi-Score/commit/ff1dfdbe6356b98a6087540f215b9a9db6db7c11"
  },
  {
    index: 1,
    id: "GH-02-EXTRACTION-GYM",
    ecosystem: "github",
    artifact_type: "commit_sha",
    name: "egraphs-good/extraction-gym",
    locator: "903ba0f818b50608fe20ae9e0f03c35cb27bc50a",
    published_at: "2026-02-02T04:59:05Z",
    source_url: "https://github.com/egraphs-good/extraction-gym/commit/903ba0f818b50608fe20ae9e0f03c35cb27bc50a"
  },
  {
    index: 2,
    id: "GL-01-LIBEIGEN",
    ecosystem: "gitlab",
    artifact_type: "commit_sha",
    name: "libeigen/eigen",
    locator: "811a18cca6d2c9b66036ed38d2b7a0cbdeaa1a42",
    published_at: "2026-11-27T16:12:09.000-08:00",
    source_url: "https://gitlab.com/libeigen/eigen/-/commit/811a18cca6d2c9b66036ed38d2b7a0cbdeaa1a42"
  },
  {
    index: 3,
    id: "GL-02-GRAPHVIZ",
    ecosystem: "gitlab",
    artifact_type: "commit_sha",
    name: "graphviz/graphviz",
    locator: "f75ca736c913a0ba40cb51e10a85e0f57db53acc",
    published_at: "2026-11-28T15:56:53.000+00:00",
    source_url: "https://gitlab.com/graphviz/graphviz/-/commit/f75ca736c913a0ba40cb51e10a85e0f57db53acc"
  },
  {
    index: 4,
    id: "HF-01-DEEPSEEK-PROVER-V15-RL",
    ecosystem: "huggingface",
    artifact_type: "model_card_hash",
    name: "deepseek-ai/DeepSeek-Prover-V1.5-RL",
    locator: "sha256:9992d89864c81172fd4d244e046ad200c598fc820f55ccaa9a04869d78933aae|oid:ebde580bdcba261941d5b0851dd68175569f9692",
    published_at: "2024-08-16T00:00:00Z",
    source_url: "https://huggingface.co/deepseek-ai/DeepSeek-Prover-V1.5-RL/blob/main/README.md"
  },
  {
    index: 5,
    id: "HF-02-LEANDOJO-TACGEN-BYT5",
    ecosystem: "huggingface",
    artifact_type: "model_card_hash",
    name: "kaiyuy/leandojo-lean4-tacgen-byt5-small",
    locator: "sha256:a510b601c1a1f33aa0a973dff8c4788e66b4225b332459430921e950259ff423|oid:7457190c29e27afceec2cc6525d2c7c1f7890c13",
    published_at: "2023-09-25T00:00:00Z",
    source_url: "https://huggingface.co/kaiyuy/leandojo-lean4-tacgen-byt5-small/blob/main/README.md"
  },
  {
    index: 6,
    id: "ZN-01-CONFLUENCE-LEAN4",
    ecosystem: "zenodo",
    artifact_type: "zenodo_doi",
    name: "Generalized Confluence in Lean 4",
    locator: "doi:10.5281/zenodo.24368904|md5:e449fdd790be260630de4081ed79aacf",
    published_at: "2026-11-19",
    source_url: "https://zenodo.org/records/24368904"
  },
  {
    index: 7,
    id: "ZN-02-CONSISTENT-HISTORIES-LEAN4",
    ecosystem: "zenodo",
    artifact_type: "zenodo_doi",
    name: "Consistent Histories in Lean 4",
    locator: "doi:10.5281/zenodo.21074395|md5:63dc5d5d4001f1863d5b36b1a65c61da",
    published_at: "2026-07-15",
    source_url: "https://zenodo.org/records/21074395"
  }
];

function canonicalDescriptor(a) {
  return a.ecosystem + "|" + a.artifact_type + "|" + a.name + "|" + a.locator;
}

function toHex(uint8) {
  return Array.from(uint8).map((b) => b.toString(16).padStart(2, "0")).join("");
}

function fromHex(hex) {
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

async function sha256Bytes(data) {
  const buf = await subtle.digest("SHA-256", data);
  return new Uint8Array(buf);
}

async function hashLeafRfc9162(canonicalBytes) {
  return sha256Bytes(concatBytes(new Uint8Array([0x00]), canonicalBytes));
}

async function hashNodeRfc9162(leftBytes, rightBytes) {
  return sha256Bytes(concatBytes(new Uint8Array([0x01]), leftBytes, rightBytes));
}

function decodeLittleEndianScalar(bytes32) {
  let acc = 0n;
  for (let i = 31; i >= 0; i--) {
    acc = (acc << 8n) | BigInt(bytes32[i]);
  }
  return acc;
}

async function buildTreeAndAttest(keyPair) {
  const rawHashes = [];
  const leafHashes = [];
  const canonicalStrings = [];

  for (const a of ARTIFACTS) {
    const desc = canonicalDescriptor(a);
    canonicalStrings.push(desc);
    const descBytes = encoder.encode(desc);
    const rawH = await sha256Bytes(descBytes);
    const leafH = await hashLeafRfc9162(descBytes);
    rawHashes.push(rawH);
    leafHashes.push(leafH);
  }

  const levels = [leafHashes];
  let current = leafHashes;
  while (current.length > 1) {
    const next = [];
    for (let i = 0; i < current.length; i += 2) {
      next.push(await hashNodeRfc9162(current[i], current[i + 1]));
    }
    levels.push(next);
    current = next;
  }
  const rootBytes = levels[levels.length - 1][0];

  const proofs = [];
  for (let idx = 0; idx < leafHashes.length; idx++) {
    let curIdx = idx;
    const steps = [];
    for (let lvl = 0; lvl < levels.length - 1; lvl++) {
      const isRightNode = (curIdx % 2) === 1;
      const siblingIdx = isRightNode ? curIdx - 1 : curIdx + 1;
      const siblingBytes = levels[lvl][siblingIdx];
      steps.push({
        level: lvl,
        sibling_position: isRightNode ? "left" : "right",
        direction_bit: isRightNode ? 1 : 0,
        sibling_hash: toHex(siblingBytes)
      });
      curIdx = Math.floor(curIdx / 2);
    }
    const wireBytes = new Uint8Array(steps.length * 33);
    steps.forEach((st, sIdx) => {
      wireBytes[sIdx * 33] = st.direction_bit;
      wireBytes.set(fromHex(st.sibling_hash), sIdx * 33 + 1);
    });
    proofs.push({
      leaf_index: idx,
      artifact_id: ARTIFACTS[idx].id,
      canonical_descriptor: canonicalStrings[idx],
      artifact_sha256: toHex(rawHashes[idx]),
      leaf_hash_rfc9162: toHex(leafHashes[idx]),
      wire_proof_bytes_len: wireBytes.byteLength,
      json_proof_bytes_len: encoder.encode(JSON.stringify(steps)).byteLength,
      steps
    });
  }

  const sigBuf = await subtle.sign({ name: "Ed25519" }, keyPair.privateKey, rootBytes);
  const sigBytes = new Uint8Array(sigBuf);
  const rBytes = sigBytes.slice(0, 32);
  const sBytes = sigBytes.slice(32, 64);
  const sScalar = decodeLittleEndianScalar(sBytes);
  const isCanonicalS = sScalar < ED25519_L;

  return {
    rootBytes,
    sigBytes,
    rHex: toHex(rBytes),
    sHex: toHex(sBytes),
    sScalarDec: sScalar.toString(10),
    isCanonicalS,
    levelsHex: levels.map((lvl) => lvl.map(toHex)),
    proofs
  };
}

async function verifyLeafAndEdgeGuard(publicKey, rootHex, sigHex, proofObj) {
  const rootBytes = fromHex(rootHex);
  const sigBytes = fromHex(sigHex);
  if (sigBytes.length !== 64 || rootBytes.length !== 32) {
    return false;
  }
  const sScalar = decodeLittleEndianScalar(sigBytes.slice(32, 64));
  if (sScalar >= ED25519_L) {
    return false;
  }
  const sigValid = await subtle.verify({ name: "Ed25519" }, publicKey, sigBytes, rootBytes);
  if (!sigValid) {
    return false;
  }
  const descBytes = encoder.encode(proofObj.canonical_descriptor);
  let acc = await hashLeafRfc9162(descBytes);
  if (toHex(acc) !== proofObj.leaf_hash_rfc9162) {
    return false;
  }
  for (const st of proofObj.steps) {
    const sib = fromHex(st.sibling_hash);
    if (st.sibling_position === "left") {
      acc = await hashNodeRfc9162(sib, acc);
    } else {
      acc = await hashNodeRfc9162(acc, sib);
    }
  }
  return toHex(acc) === rootHex;
}

function computeEcosystemVendiScore(artifacts) {
  const ecosystems = ["github", "gitlab", "huggingface", "zenodo"];
  const n = artifacts.length;
  const counts = {};
  for (const e of ecosystems) counts[e] = 0;
  for (const a of artifacts) counts[a.ecosystem] = (counts[a.ecosystem] || 0) + 1;
  let shannon = 0;
  const eigenvalues = [];
  for (const e of ecosystems) {
    const p = counts[e] / n;
    eigenvalues.push(p);
    if (p > 0) {
      shannon -= p * Math.log(p);
    }
  }
  return {
    vendi_q1_ecosystem_diversity: Number(Math.exp(shannon).toFixed(6)),
    eigenvalues,
    monoculture_baseline_vendi_q1: 1.0,
    minimum_diversity_gate_threshold: 3.5,
    gate_passed: Math.exp(shannon) >= 3.5
  };
}

async function main() {
  const outTarget = process.argv[2] || "benchmarks/attestation_2fad65_v2.json";
  const pkcs8Prefix = fromHex("302e020100300506032b657004220420");
  const seedMaterial = await sha256Bytes(encoder.encode("AlpLab-v15-EdgeGuard-KONU4-2FAD65-Deterministic-Seed-v2"));
  const pkcs8Bytes = concatBytes(pkcs8Prefix, seedMaterial);

  const privateKey = await subtle.importKey("pkcs8", pkcs8Bytes, { name: "Ed25519" }, true, ["sign"]);
  const jwkPriv = await subtle.exportKey("jwk", privateKey);
  const jwkPub = { kty: jwkPriv.kty, crv: jwkPriv.crv, x: jwkPriv.x, ext: true };
  const publicKey = await subtle.importKey("jwk", jwkPub, { name: "Ed25519" }, true, ["verify"]);
  const rawPubBytes = new Uint8Array(await subtle.exportKey("raw", publicKey));

  for (let w = 0; w < 25; w++) {
    await buildTreeAndAttest({ privateKey, publicKey });
  }

  const RUNS = 200;
  const signTimesMs = [];
  let lastBuild = null;
  for (let r = 0; r < RUNS; r++) {
    const t0 = performance.now();
    lastBuild = await buildTreeAndAttest({ privateKey, publicKey });
    const t1 = performance.now();
    signTimesMs.push(t1 - t0);
  }

  const rootHex = toHex(lastBuild.rootBytes);
  const sigHex = toHex(lastBuild.sigBytes);

  const verifyTimesMs = [];
  let validCount = 0;
  let totalChecks = 0;
  for (let r = 0; r < RUNS; r++) {
    const t0 = performance.now();
    for (const p of lastBuild.proofs) {
      const ok = await verifyLeafAndEdgeGuard(publicKey, rootHex, sigHex, p);
      if (r === 0) {
        totalChecks += 1;
        if (ok) validCount += 1;
      }
    }
    const t1 = performance.now();
    verifyTimesMs.push(t1 - t0);
  }

  let tamperRejected = 0;
  for (const p of lastBuild.proofs) {
    const tampered = { ...p, canonical_descriptor: p.canonical_descriptor + "|tampered" };
    const ok = await verifyLeafAndEdgeGuard(publicKey, rootHex, sigHex, tampered);
    if (!ok) tamperRejected += 1;
  }
  const sOrig = decodeLittleEndianScalar(lastBuild.sigBytes.slice(32, 64));
  const sMalleable = sOrig + ED25519_L;
  const malBytes = new Uint8Array(64);
  malBytes.set(lastBuild.sigBytes.slice(0, 32), 0);
  let tmp = sMalleable;
  for (let i = 0; i < 32; i++) {
    malBytes[32 + i] = Number(tmp & 0xffn);
    tmp >>= 8n;
  }
  const malOk = await verifyLeafAndEdgeGuard(publicKey, rootHex, toHex(malBytes), lastBuild.proofs[0]);
  const malleableBlocked = !malOk;

  signTimesMs.sort((a, b) => a - b);
  verifyTimesMs.sort((a, b) => a - b);
  const mean = (arr) => arr.reduce((s, x) => s + x, 0) / arr.length;
  const pct = (arr, q) => arr[Math.min(arr.length - 1, Math.floor(arr.length * q))];
  const vendiStats = computeEcosystemVendiScore(ARTIFACTS);

  const attestation = {
    schema_version: "2.0.0-rfc9162-edgeguard-vendi",
    package_code: "HIBRIT-KESIF-202611290743-2FAD65",
    task_id: "IS-K4-PROOFGATE-VENDI-MERKLE-ATTEST-V2-20261129",
    topic_id: "KONU-4-ONCU-ARGE-VITRIN",
    timestamp_utc: "2026-11-29T08:15:00Z",
    hash_algorithm: "SHA-256 (WebCrypto subtle.digest + RFC 9162 0x00/0x01 domain separation)",
    signature_algorithm: "Ed25519 (WebCrypto subtle.sign/verify + EdgeGuard RFC 8032 S < L gate)",
    edge_guard: {
      public_key_hex: toHex(rawPubBytes),
      public_key_jwk_x: jwkPub.x,
      signature_hex: sigHex,
      signature_r_hex: lastBuild.rHex,
      signature_s_hex: lastBuild.sHex,
      signature_s_scalar_dec: lastBuild.sScalarDec,
      ed25519_group_order_l_dec: ED25519_L.toString(10),
      canonical_s_lt_l: lastBuild.isCanonicalS,
      malleable_s_plus_l_rejected: malleableBlocked
    },
    merkle_tree: {
      leaf_count: ARTIFACTS.length,
      tree_depth: 3,
      domain_separation: { leaf_prefix_hex: "00", node_prefix_hex: "01" },
      merkle_root_hex: rootHex,
      levels_hex: lastBuild.levelsHex
    },
    vendi_provenance_diversity: vendiStats,
    artifacts: ARTIFACTS,
    proofs: lastBuild.proofs,
    benchmarks: {
      runtime: "Node.js " + process.version + " WebCrypto (SubtleCrypto)",
      iterations: RUNS,
      batch_size_artifacts: 8,
      sign_8_artifacts_mean_ms: Number(mean(signTimesMs).toFixed(4)),
      sign_8_artifacts_median_ms: Number(pct(signTimesMs, 0.5).toFixed(4)),
      sign_8_artifacts_p95_ms: Number(pct(signTimesMs, 0.95).toFixed(4)),
      verify_8_artifacts_mean_ms: Number(mean(verifyTimesMs).toFixed(4)),
      verify_8_artifacts_median_ms: Number(pct(verifyTimesMs, 0.5).toFixed(4)),
      verify_8_artifacts_p95_ms: Number(pct(verifyTimesMs, 0.95).toFixed(4)),
      single_proof_wire_bytes: lastBuild.proofs[0].wire_proof_bytes_len,
      total_8_proofs_wire_bytes: lastBuild.proofs.reduce((s, p) => s + p.wire_proof_bytes_len, 0),
      single_proof_json_bytes_avg: Number(mean(lastBuild.proofs.map((p) => p.json_proof_bytes_len)).toFixed(1)),
      total_8_proofs_json_bytes: lastBuild.proofs.reduce((s, p) => s + p.json_proof_bytes_len, 0),
      valid_proofs_passed: validCount,
      valid_proofs_total: totalChecks,
      verification_success_rate_pct: Number(((validCount / totalChecks) * 100).toFixed(2)),
      adversarial_tamper_rejected: tamperRejected,
      adversarial_tamper_total: 8,
      adversarial_rejection_rate_pct: Number(((tamperRejected / 8) * 100).toFixed(2)),
      cost_usd: "0.00 USD"
    }
  };

  fs.mkdirSync(path.dirname(outTarget), { recursive: true });
  fs.writeFileSync(outTarget, JSON.stringify(attestation, null, 2) + "\n", "utf-8");
  console.log(JSON.stringify({ outTarget, merkle_root_hex: rootHex, benchmarks: attestation.benchmarks }, null, 2));
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
