// SPDX-License-Identifier: MIT
/**
 * ProofGate Data-SBOM Merkle Tree + Per-Leaf Ed25519 Signing (WebCrypto API).
 *
 * Implements:
 * 1. RFC 6962 domain-separated Merkle Tree (0x00 leaf / 0x01 node) over Data-SBOM records.
 * 2. Per-leaf Ed25519 signing via WebCrypto API (`crypto.subtle`) + ProofGate v1 Proof Object.
 * 3. Stateless leaf inclusion + Ed25519 signature verification and 1000-record benchmark.
 *
 * Zero external runtime dependencies. Compatible with Browsers, Cloudflare Workers, Deno, Bun, Node 18+.
 */

export const LEAF_PREFIX = new Uint8Array([0x00]);
export const NODE_PREFIX = new Uint8Array([0x01]);
export const PROOFGATE_DATASBOM_SCHEMA = "proofgate.datasbom.merkle.ed25519.v1" as const;

export interface DataSbomRecord {
  readonly record_id: string;
  readonly dataset_name: string;
  readonly version: string;
  readonly license: string;
  readonly source_uri: string;
  readonly content_sha256: string;
  readonly collected_at_utc: string;
  readonly lineage_tags?: ReadonlyArray<string>;
}

export interface SignedSbomLeaf {
  readonly record: DataSbomRecord;
  readonly canonical_payload_sha256: string;
  readonly signer_public_key_hex: string;
  readonly leaf_signature_hex: string;
  readonly leaf_hash_hex: string;
}

export interface ProofGateDataSbomProof {
  readonly schema: typeof PROOFGATE_DATASBOM_SCHEMA;
  readonly gate_id: string;
  readonly hash_algorithm: "SHA-256";
  readonly signature_algorithm: "Ed25519";
  readonly domain_separation: {
    readonly leaf_prefix_hex: "00";
    readonly node_prefix_hex: "01";
  };
  readonly tree_size: number;
  readonly merkle_root_hex: string;
  readonly created_at_utc: string;
  readonly root_attestation: {
    readonly root_signer_public_key_hex: string;
    readonly root_signature_hex: string;
    readonly attestation_payload_sha256: string;
  };
  readonly policy: {
    readonly per_leaf_ed25519_required: true;
    readonly rfc6962_domain_separated: true;
  };
}

export interface VerificationResult {
  readonly valid: boolean;
  readonly code: string;
  readonly reason: string;
  readonly checks: Record<string, boolean>;
}

export interface BenchmarkReport {
  readonly runtime: string;
  readonly node_version: string;
  readonly record_count: number;
  readonly leaf_signing_total_ms: number;
  readonly leaf_signing_mean_ms: number;
  readonly merkle_build_ms: number;
  readonly proof_object_creation_ms: number;
  readonly inclusion_proof_gen_total_ms: number;
  readonly verify_all_1000_sequential_ms: number;
  readonly verify_all_1000_parallel_ms: number;
  readonly verify_single_record_mean_ms: number;
  readonly verify_single_record_median_ms: number;
  readonly verify_single_record_p95_ms: number;
  readonly verify_single_record_p99_ms: number;
  readonly root_attestation_verify_ms: number;
  readonly all_1000_verified: boolean;
  readonly tamper_tests: {
    readonly mutated_record_rejected: boolean;
    readonly forged_leaf_sig_rejected: boolean;
    readonly mutated_root_rejected: boolean;
  };
  readonly proof_object_sample: ProofGateDataSbomProof;
}

function getSubtleCrypto(): SubtleCrypto {
  const g = globalThis as unknown as { crypto?: { subtle?: SubtleCrypto } };
  if (g.crypto && g.crypto.subtle) {
    return g.crypto.subtle;
  }
  throw new Error("WebCrypto SubtleCrypto is not available in this runtime.");
}

export function bytesToHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i += 1) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

export function hexToBytes(hex: string): Uint8Array {
  if (hex.length % 2 !== 0 || /[^0-9a-fA-F]/.test(hex)) {
    throw new Error("Invalid hex string");
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i += 1) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

function concatBytes(parts: ReadonlyArray<Uint8Array>): Uint8Array {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let offset = 0;
  for (const p of parts) {
    out.set(p, offset);
    offset += p.length;
  }
  return out;
}

export function canonicalJson(value: unknown): string {
  if (value === null || typeof value !== "object") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return "[" + value.map((item) => canonicalJson(item)).join(",") + "]";
  }
  const obj = value as Record<string, unknown>;
  const keys = Object.keys(obj)
    .filter((k) => obj[k] !== undefined)
    .sort();
  return (
    "{" +
    keys.map((k) => JSON.stringify(k) + ":" + canonicalJson(obj[k])).join(",") +
    "}"
  );
}

export function largestPowerOfTwoLessThan(n: number): number {
  if (n < 2) throw new Error("n must be >= 2");
  let k = 1;
  while (k * 2 < n) k *= 2;
  return k;
}

export async function sha256(data: Uint8Array): Promise<Uint8Array> {
  const digest = await getSubtleCrypto().digest("SHA-256", data);
  return new Uint8Array(digest);
}

export async function hashLeaf(payload: Uint8Array): Promise<Uint8Array> {
  return sha256(concatBytes([LEAF_PREFIX, payload]));
}

export async function hashChildren(left: Uint8Array, right: Uint8Array): Promise<Uint8Array> {
  if (left.length !== 32 || right.length !== 32) {
    throw new Error("Merkle child hashes must be 32 bytes each");
  }
  return sha256(concatBytes([NODE_PREFIX, left, right]));
}

export async function generateEd25519KeyPair(): Promise<CryptoKeyPair> {
  const kp = await getSubtleCrypto().generateKey(
    { name: "Ed25519" },
    true,
    ["sign", "verify"]
  );
  return kp as CryptoKeyPair;
}

export async function exportPublicKeyHex(publicKey: CryptoKey): Promise<string> {
  const raw = await getSubtleCrypto().exportKey("raw", publicKey);
  return bytesToHex(new Uint8Array(raw));
}

export async function importEd25519PublicKeyHex(pubHex: string): Promise<CryptoKey> {
  return getSubtleCrypto().importKey(
    "raw",
    hexToBytes(pubHex),
    { name: "Ed25519" },
    true,
    ["verify"]
  );
}

const textEncoder = new TextEncoder();

export function encodeSignedLeafCommitment(
  canonicalPayloadSha256: string,
  signerPublicKeyHex: string,
  leafSignatureHex: string
): Uint8Array {
  const commitment = canonicalJson({
    canonical_payload_sha256: canonicalPayloadSha256,
    leaf_signature_hex: leafSignatureHex,
    schema: "proofgate.datasbom.leaf.v1",
    signer_public_key_hex: signerPublicKeyHex,
  });
  return textEncoder.encode(commitment);
}

export async function signDataSbomLeaf(
  record: DataSbomRecord,
  keyPair: CryptoKeyPair,
  cachedPublicKeyHex?: string
): Promise<SignedSbomLeaf> {
  const canonicalBytes = textEncoder.encode(canonicalJson(record));
  const payloadDigest = await sha256(canonicalBytes);
  const canonicalPayloadSha256 = bytesToHex(payloadDigest);

  const sigBuf = await getSubtleCrypto().sign(
    { name: "Ed25519" },
    keyPair.privateKey,
    canonicalBytes
  );
  const leafSignatureHex = bytesToHex(new Uint8Array(sigBuf));
  const signerPublicKeyHex =
    cachedPublicKeyHex ?? (await exportPublicKeyHex(keyPair.publicKey));

  const commitmentBytes = encodeSignedLeafCommitment(
    canonicalPayloadSha256,
    signerPublicKeyHex,
    leafSignatureHex
  );
  const leafHashBytes = await hashLeaf(commitmentBytes);

  return {
    record,
    canonical_payload_sha256: canonicalPayloadSha256,
    signer_public_key_hex: signerPublicKeyHex,
    leaf_signature_hex: leafSignatureHex,
    leaf_hash_hex: bytesToHex(leafHashBytes),
  };
}

export async function verifySignedSbomLeaf(
  leaf: SignedSbomLeaf,
  preImportedPubKey?: CryptoKey
): Promise<boolean> {
  try {
    const canonicalBytes = textEncoder.encode(canonicalJson(leaf.record));
    const recomputedPayloadHex = bytesToHex(await sha256(canonicalBytes));
    if (recomputedPayloadHex !== leaf.canonical_payload_sha256) {
      return false;
    }
    const pubKey =
      preImportedPubKey ?? (await importEd25519PublicKeyHex(leaf.signer_public_key_hex));
    const sigOk = await getSubtleCrypto().verify(
      { name: "Ed25519" },
      pubKey,
      hexToBytes(leaf.leaf_signature_hex),
      canonicalBytes
    );
    if (!sigOk) return false;

    const commitmentBytes = encodeSignedLeafCommitment(
      leaf.canonical_payload_sha256,
      leaf.signer_public_key_hex,
      leaf.leaf_signature_hex
    );
    const recomputedLeafHash = bytesToHex(await hashLeaf(commitmentBytes));
    return recomputedLeafHash === leaf.leaf_hash_hex;
  } catch {
    return false;
  }
}

export class DataSbomMerkleTree {
  private readonly leafHashes: Uint8Array[];
  private readonly cache: Map<string, Uint8Array>;
  public readonly root: Uint8Array;
  public readonly leaves: ReadonlyArray<SignedSbomLeaf>;

  private constructor(
    leaves: ReadonlyArray<SignedSbomLeaf>,
    leafHashes: Uint8Array[],
    cache: Map<string, Uint8Array>,
    root: Uint8Array
  ) {
    this.leaves = leaves;
    this.leafHashes = leafHashes;
    this.cache = cache;
    this.root = root;
  }

  public static async build(signedLeaves: ReadonlyArray<SignedSbomLeaf>): Promise<DataSbomMerkleTree> {
    const leafHashes = signedLeaves.map((leaf) => hexToBytes(leaf.leaf_hash_hex));
    const cache = new Map<string, Uint8Array>();
    const root =
      leafHashes.length === 0
        ? await sha256(new Uint8Array(0))
        : await DataSbomMerkleTree.computeSubtree(leafHashes, cache, 0, leafHashes.length);
    return new DataSbomMerkleTree(signedLeaves, leafHashes, cache, root);
  }

  private static async computeSubtree(
    leafHashes: ReadonlyArray<Uint8Array>,
    cache: Map<string, Uint8Array>,
    start: number,
    end: number
  ): Promise<Uint8Array> {
    const count = end - start;
    if (count === 1) return leafHashes[start];
    const key = String(start) + ":" + String(end);
    const hit = cache.get(key);
    if (hit !== undefined) return hit;
    const k = largestPowerOfTwoLessThan(count);
    const left = await DataSbomMerkleTree.computeSubtree(leafHashes, cache, start, start + k);
    const right = await DataSbomMerkleTree.computeSubtree(leafHashes, cache, start + k, end);
    const digest = await hashChildren(left, right);
    cache.set(key, digest);
    return digest;
  }

  public get size(): number {
    return this.leafHashes.length;
  }

  public get rootHex(): string {
    return bytesToHex(this.root);
  }

  private getCachedSubtree(start: number, end: number): Uint8Array {
    if (end - start === 1) return this.leafHashes[start];
    const key = String(start) + ":" + String(end);
    const hit = this.cache.get(key);
    if (hit === undefined) throw new Error("Missing cached subtree " + key);
    return hit;
  }

  public inclusionProof(leafIndex: number): Uint8Array[] {
    if (leafIndex < 0 || leafIndex >= this.size) {
      throw new RangeError("leafIndex out of range");
    }
    return this.buildPath(leafIndex, 0, this.size);
  }

  private buildPath(m: number, start: number, end: number): Uint8Array[] {
    const count = end - start;
    if (count === 1) return [];
    const k = largestPowerOfTwoLessThan(count);
    if (m < k) {
      return [...this.buildPath(m, start, start + k), this.getCachedSubtree(start + k, end)];
    }
    return [...this.buildPath(m - k, start + k, end), this.getCachedSubtree(start, start + k)];
  }
}

export async function verifyInclusionProofByLeafHash(
  leafHash: Uint8Array,
  leafIndex: number,
  treeSize: number,
  proof: ReadonlyArray<Uint8Array>,
  expectedRoot: Uint8Array
): Promise<boolean> {
  if (
    treeSize <= 0 ||
    leafIndex < 0 ||
    leafIndex >= treeSize ||
    leafHash.length !== 32 ||
    expectedRoot.length !== 32
  ) {
    return false;
  }
  let fn = leafIndex;
  let sn = treeSize - 1;
  let r = leafHash;
  for (const p of proof) {
    if (p.length !== 32 || sn === 0) return false;
    if ((fn & 1) === 1 || fn === sn) {
      r = await hashChildren(p, r);
      while ((fn & 1) === 0 && fn !== 0) {
        fn >>= 1;
        sn >>= 1;
      }
    } else {
      r = await hashChildren(r, p);
    }
    fn >>= 1;
    sn >>= 1;
  }
  return sn === 0 && bytesEqual(r, expectedRoot);
}

function canonicalRootAttestationBytes(
  gateId: string,
  treeSize: number,
  merkleRootHex: string,
  createdAtUtc: string
): Uint8Array {
  return textEncoder.encode(
    canonicalJson({
      created_at_utc: createdAtUtc,
      gate_id: gateId,
      hash_algorithm: "SHA-256",
      merkle_root_hex: merkleRootHex,
      schema: PROOFGATE_DATASBOM_SCHEMA,
      signature_algorithm: "Ed25519",
      tree_size: treeSize,
    })
  );
}

export async function toProofGateProofObject(
  tree: DataSbomMerkleTree,
  rootKeyPair: CryptoKeyPair,
  gateId: string = "PG-DATASBOM-MERKLE-ED25519-V1",
  createdAtUtc: string = new Date().toISOString()
): Promise<ProofGateDataSbomProof> {
  const attestationBytes = canonicalRootAttestationBytes(
    gateId,
    tree.size,
    tree.rootHex,
    createdAtUtc
  );
  const attestationPayloadSha256 = bytesToHex(await sha256(attestationBytes));
  const rootSigBuf = await getSubtleCrypto().sign(
    { name: "Ed25519" },
    rootKeyPair.privateKey,
    attestationBytes
  );
  const rootPubHex = await exportPublicKeyHex(rootKeyPair.publicKey);

  return {
    schema: PROOFGATE_DATASBOM_SCHEMA,
    gate_id: gateId,
    hash_algorithm: "SHA-256",
    signature_algorithm: "Ed25519",
    domain_separation: {
      leaf_prefix_hex: "00",
      node_prefix_hex: "01",
    },
    tree_size: tree.size,
    merkle_root_hex: tree.rootHex,
    created_at_utc: createdAtUtc,
    root_attestation: {
      root_signer_public_key_hex: rootPubHex,
      root_signature_hex: bytesToHex(new Uint8Array(rootSigBuf)),
      attestation_payload_sha256: attestationPayloadSha256,
    },
    policy: {
      per_leaf_ed25519_required: true,
      rfc6962_domain_separated: true,
    },
  };
}

export async function verifyProofGateRootAttestation(
  proofObj: ProofGateDataSbomProof,
  preImportedRootPubKey?: CryptoKey
): Promise<boolean> {
  try {
    if (proofObj.schema !== PROOFGATE_DATASBOM_SCHEMA) return false;
    const attestationBytes = canonicalRootAttestationBytes(
      proofObj.gate_id,
      proofObj.tree_size,
      proofObj.merkle_root_hex,
      proofObj.created_at_utc
    );
    const recomputedSha = bytesToHex(await sha256(attestationBytes));
    if (recomputedSha !== proofObj.root_attestation.attestation_payload_sha256) {
      return false;
    }
    const pubKey =
      preImportedRootPubKey ??
      (await importEd25519PublicKeyHex(proofObj.root_attestation.root_signer_public_key_hex));
    return await getSubtleCrypto().verify(
      { name: "Ed25519" },
      pubKey,
      hexToBytes(proofObj.root_attestation.root_signature_hex),
      attestationBytes
    );
  } catch {
    return false;
  }
}

export async function verifyRecordAgainstProofGate(
  leaf: SignedSbomLeaf,
  leafIndex: number,
  inclusionProof: ReadonlyArray<Uint8Array>,
  proofObj: ProofGateDataSbomProof,
  cachedLeafPubKey?: CryptoKey
): Promise<VerificationResult> {
  const leafSigOk = await verifySignedSbomLeaf(leaf, cachedLeafPubKey);
  if (!leafSigOk) {
    return {
      valid: false,
      code: "LEAF_ED25519_OR_HASH_INVALID",
      reason: "Leaf Ed25519 signature or canonical payload digest verification failed",
      checks: { leaf_signature_valid: false, merkle_inclusion_valid: false },
    };
  }
  const merkleOk = await verifyInclusionProofByLeafHash(
    hexToBytes(leaf.leaf_hash_hex),
    leafIndex,
    proofObj.tree_size,
    inclusionProof,
    hexToBytes(proofObj.merkle_root_hex)
  );
  if (!merkleOk) {
    return {
      valid: false,
      code: "MERKLE_INCLUSION_INVALID",
      reason: "RFC 6962 Merkle inclusion proof does not match ProofGate root hash",
      checks: { leaf_signature_valid: true, merkle_inclusion_valid: false },
    };
  }
  return {
    valid: true,
    code: "PROOFGATE_DATASBOM_RECORD_VERIFIED",
    reason: "Per-leaf Ed25519 signature and RFC 6962 Merkle inclusion verified",
    checks: { leaf_signature_valid: true, merkle_inclusion_valid: true },
  };
}

export async function generateSyntheticSbomRecords(count: number): Promise<DataSbomRecord[]> {
  const records: DataSbomRecord[] = [];
  for (let i = 0; i < count; i += 1) {
    const id = "sbom-ds-" + String(i).padStart(4, "0");
    const digest = bytesToHex(await sha256(textEncoder.encode("dataset-payload-" + id)));
    records.push({
      record_id: id,
      dataset_name: "alplab-corpus-shard-" + String(i % 16).padStart(2, "0"),
      version: "1.0." + String(i % 10),
      license: i % 3 === 0 ? "Apache-2.0" : i % 3 === 1 ? "CC-BY-4.0" : "MIT",
      source_uri: "https://datasets.alplab.org/v1/shards/" + id + ".parquet",
      content_sha256: digest,
      collected_at_utc: "2026-12-04T13:39:00.000Z",
      lineage_tags: ["data-sbom", "proofgate-v1", "batch-" + String(Math.floor(i / 100))],
    });
  }
  return records;
}

export async function benchmarkDataSbom1000(count: number = 1000): Promise<BenchmarkReport> {
  const records = await generateSyntheticSbomRecords(count);
  const leafKeyPair = await generateEd25519KeyPair();
  const rootKeyPair = await generateEd25519KeyPair();
  const leafPubHex = await exportPublicKeyHex(leafKeyPair.publicKey);

  const tSign0 = performance.now();
  const signedLeaves: SignedSbomLeaf[] = [];
  for (let i = 0; i < count; i += 1) {
    signedLeaves.push(await signDataSbomLeaf(records[i], leafKeyPair, leafPubHex));
  }
  const leafSigningTotalMs = performance.now() - tSign0;

  const tBuild0 = performance.now();
  const tree = await DataSbomMerkleTree.build(signedLeaves);
  const merkleBuildMs = performance.now() - tBuild0;

  const tProofObj0 = performance.now();
  const proofObj = await toProofGateProofObject(
    tree,
    rootKeyPair,
    "PG-DATASBOM-MERKLE-ED25519-V1",
    "2026-12-04T13:39:00.000Z"
  );
  const proofObjMs = performance.now() - tProofObj0;

  const tGen0 = performance.now();
  const inclusionProofs: Uint8Array[][] = [];
  for (let i = 0; i < count; i += 1) {
    inclusionProofs.push(tree.inclusionProof(i));
  }
  const inclusionGenTotalMs = performance.now() - tGen0;

  const tRootVer0 = performance.now();
  const rootValid = await verifyProofGateRootAttestation(proofObj);
  const rootVerifyMs = performance.now() - tRootVer0;

  const importedLeafPub = await importEd25519PublicKeyHex(leafPubHex);
  const perRecordMs: number[] = [];
  let allVerified = rootValid;
  const tSeq0 = performance.now();
  for (let i = 0; i < count; i += 1) {
    const r0 = performance.now();
    const res = await verifyRecordAgainstProofGate(
      signedLeaves[i],
      i,
      inclusionProofs[i],
      proofObj,
      importedLeafPub
    );
    perRecordMs.push(performance.now() - r0);
    if (!res.valid) allVerified = false;
  }
  const seqTotalMs = performance.now() - tSeq0;

  const tPar0 = performance.now();
  const parResults = await Promise.all(
    signedLeaves.map((leaf, idx) =>
      verifyRecordAgainstProofGate(leaf, idx, inclusionProofs[idx], proofObj, importedLeafPub)
    )
  );
  const parTotalMs = performance.now() - tPar0;
  if (!parResults.every((r) => r.valid)) allVerified = false;

  const mutatedLeaf: SignedSbomLeaf = {
    ...signedLeaves[42],
    record: { ...signedLeaves[42].record, license: "Proprietary-Tampered" },
  };
  const mutatedRes = await verifyRecordAgainstProofGate(
    mutatedLeaf,
    42,
    inclusionProofs[42],
    proofObj,
    importedLeafPub
  );

  const forgedSigBytes = hexToBytes(signedLeaves[7].leaf_signature_hex);
  forgedSigBytes[0] ^= 0xff;
  const forgedLeaf: SignedSbomLeaf = {
    ...signedLeaves[7],
    leaf_signature_hex: bytesToHex(forgedSigBytes),
  };
  const forgedRes = await verifyRecordAgainstProofGate(
    forgedLeaf,
    7,
    inclusionProofs[7],
    proofObj,
    importedLeafPub
  );

  const mutatedRootBytes = hexToBytes(proofObj.merkle_root_hex);
  mutatedRootBytes[0] ^= 0x01;
  const mutatedProofObj: ProofGateDataSbomProof = {
    ...proofObj,
    merkle_root_hex: bytesToHex(mutatedRootBytes),
  };
  const mutatedRootOk = await verifyProofGateRootAttestation(mutatedProofObj);

  const sorted = [...perRecordMs].sort((a, b) => a - b);
  const meanMs = perRecordMs.reduce((a, b) => a + b, 0) / perRecordMs.length;
  const medianMs = sorted[Math.floor(sorted.length / 2)];
  const p95Ms = sorted[Math.floor(0.95 * (sorted.length - 1))];
  const p99Ms = sorted[Math.floor(0.99 * (sorted.length - 1))];

  const proc = (globalThis as unknown as { process?: { version?: string } }).process;

  return {
    runtime: "WebCrypto API (crypto.subtle)",
    node_version: proc?.version ?? "browser-or-edge",
    record_count: count,
    leaf_signing_total_ms: Number(leafSigningTotalMs.toFixed(3)),
    leaf_signing_mean_ms: Number((leafSigningTotalMs / count).toFixed(4)),
    merkle_build_ms: Number(merkleBuildMs.toFixed(3)),
    proof_object_creation_ms: Number(proofObjMs.toFixed(3)),
    inclusion_proof_gen_total_ms: Number(inclusionGenTotalMs.toFixed(3)),
    verify_all_1000_sequential_ms: Number(seqTotalMs.toFixed(3)),
    verify_all_1000_parallel_ms: Number(parTotalMs.toFixed(3)),
    verify_single_record_mean_ms: Number(meanMs.toFixed(4)),
    verify_single_record_median_ms: Number(medianMs.toFixed(4)),
    verify_single_record_p95_ms: Number(p95Ms.toFixed(4)),
    verify_single_record_p99_ms: Number(p99Ms.toFixed(4)),
    root_attestation_verify_ms: Number(rootVerifyMs.toFixed(4)),
    all_1000_verified: allVerified,
    tamper_tests: {
      mutated_record_rejected: !mutatedRes.valid,
      forged_leaf_sig_rejected: !forgedRes.valid,
      mutated_root_rejected: !mutatedRootOk,
    },
    proof_object_sample: proofObj,
  };
}
