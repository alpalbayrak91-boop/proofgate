// SPDX-FileCopyrightText: 2026 Alp Albayrak
// SPDX-License-Identifier: MIT
/**
 * ProofGate RFC 6962 Lean4 .olean Merkle Tree + WebCrypto API Ed25519 + CHRONO-HYPERMEM Cross-Check.
 *
 * Zero external dependencies. Runs natively in Browsers, Cloudflare Workers, Deno, Bun, and Node.js v22+/v26.
 * Uses standard WebCrypto API (globalThis.crypto.subtle) for SHA-256 and Ed25519.
 */

export const LEAF_PREFIX = new Uint8Array([0x00]);
export const NODE_PREFIX = new Uint8Array([0x01]);

export interface OleanTheoremArtifact {
  readonly theorem_id: string;
  readonly olean_path: string;
  readonly olean_sha256: string;
  readonly lean_version: string;
}

export interface SignedTreeHead {
  readonly epoch_label: string;
  readonly tree_size: number;
  readonly tx_time_ms: number;
  readonly valid_time_ms: number;
  readonly root_hash_hex: string;
  readonly public_key_hex: string;
  readonly signature_hex: string;
  readonly anchor_t0_root_hex: string;
}

export interface ChronoCrossCheckResult {
  readonly accepted: boolean;
  readonly code: string;
  readonly reason: string;
  readonly checks: Record<string, boolean>;
}

export function bytesToHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i += 1) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

export function hexToBytes(hex: string): Uint8Array {
  if (hex.length % 2 !== 0) {
    throw new Error("Invalid hex string length");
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

export function largestPowerOfTwoLessThan(n: number): number {
  if (n < 2) throw new Error("n must be >= 2");
  let k = 1;
  while (k * 2 < n) k *= 2;
  return k;
}

async function getWebCryptoSubtle(): Promise<SubtleCrypto> {
  if (typeof globalThis.crypto !== "undefined" && globalThis.crypto && globalThis.crypto.subtle) {
    return globalThis.crypto.subtle;
  }
  const nodeCrypto = await import("node:crypto");
  return nodeCrypto.webcrypto.subtle as unknown as SubtleCrypto;
}

export async function sha256(data: Uint8Array): Promise<Uint8Array> {
  const subtle = await getWebCryptoSubtle();
  const digest = await subtle.digest("SHA-256", data);
  return new Uint8Array(digest);
}

/** RFC 6962 Section 2.1: MTH({d(0)}) = SHA-256(0x00 || d(0)) */
export async function hashLeaf(leafPayload: Uint8Array): Promise<Uint8Array> {
  return sha256(concatBytes([LEAF_PREFIX, leafPayload]));
}

/** RFC 6962 Section 2.1: SHA-256(0x01 || left || right) */
export async function hashChildren(left: Uint8Array, right: Uint8Array): Promise<Uint8Array> {
  if (left.length !== 32 || right.length !== 32) {
    throw new Error("Child hashes must each be 32 bytes");
  }
  return sha256(concatBytes([NODE_PREFIX, left, right]));
}

export class RFC6962MerkleTree {
  private readonly leafHashes: Uint8Array[];
  private readonly cache: Map<string, Uint8Array>;
  public readonly root: Uint8Array;

  private constructor(leafHashes: Uint8Array[], cache: Map<string, Uint8Array>, root: Uint8Array) {
    this.leafHashes = leafHashes;
    this.cache = cache;
    this.root = root;
  }

  public static async build(leafPayloads: ReadonlyArray<Uint8Array>): Promise<RFC6962MerkleTree> {
    const leafHashes = await Promise.all(leafPayloads.map((p) => hashLeaf(p)));
    const cache = new Map<string, Uint8Array>();
    let root: Uint8Array;
    if (leafHashes.length === 0) {
      root = await sha256(new Uint8Array(0));
    } else {
      root = await RFC6962MerkleTree.computeSubtree(leafHashes, cache, 0, leafHashes.length);
    }
    return new RFC6962MerkleTree(leafHashes, cache, root);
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
    const left = await RFC6962MerkleTree.computeSubtree(leafHashes, cache, start, start + k);
    const right = await RFC6962MerkleTree.computeSubtree(leafHashes, cache, start + k, end);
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
    if (hit === undefined) {
      throw new Error("Missing cached subtree " + key);
    }
    return hit;
  }

  /** RFC 6962 Section 2.1.1 PATH(m, D[n]) */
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

  /** RFC 6962 Section 2.1.2 PROOF(m, D[n]) */
  public consistencyProof(firstSize: number): Uint8Array[] {
    if (firstSize <= 0 || firstSize > this.size) {
      throw new RangeError("firstSize must satisfy 0 < firstSize <= tree.size");
    }
    if (firstSize === this.size) return [];
    return this.buildSubproof(firstSize, 0, this.size, true);
  }

  private buildSubproof(m: number, start: number, end: number, isComplete: boolean): Uint8Array[] {
    const count = end - start;
    if (m === count) {
      return isComplete ? [] : [this.getCachedSubtree(start, end)];
    }
    const k = largestPowerOfTwoLessThan(count);
    if (m <= k) {
      return [
        ...this.buildSubproof(m, start, start + k, isComplete),
        this.getCachedSubtree(start + k, end),
      ];
    }
    return [
      ...this.buildSubproof(m - k, start + k, end, false),
      this.getCachedSubtree(start, start + k),
    ];
  }
}

/** RFC 6962 / RFC 9162 Section 2.1.3.2 stateless inclusion verification */
export async function verifyInclusionProof(
  leafPayload: Uint8Array,
  leafIndex: number,
  treeSize: number,
  proof: ReadonlyArray<Uint8Array>,
  expectedRoot: Uint8Array
): Promise<boolean> {
  if (treeSize <= 0 || leafIndex < 0 || leafIndex >= treeSize || expectedRoot.length !== 32) {
    return false;
  }
  let fn = leafIndex;
  let sn = treeSize - 1;
  let r = await hashLeaf(leafPayload);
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

/** RFC 6962 / RFC 9162 Section 2.1.4.2 stateless consistency verification */
export async function verifyConsistencyProof(
  firstSize: number,
  secondSize: number,
  firstRoot: Uint8Array,
  secondRoot: Uint8Array,
  proof: ReadonlyArray<Uint8Array>
): Promise<boolean> {
  if (firstSize <= 0 || secondSize <= 0 || firstSize > secondSize) return false;
  if (firstRoot.length !== 32 || secondRoot.length !== 32) return false;
  if (firstSize === secondSize) {
    return proof.length === 0 && bytesEqual(firstRoot, secondRoot);
  }
  if (proof.length === 0) return false;

  let fn = firstSize - 1;
  let sn = secondSize - 1;
  while ((fn & 1) === 1) {
    fn >>= 1;
    sn >>= 1;
  }

  let fr: Uint8Array;
  let sr: Uint8Array;
  let startIdx: number;
  if ((firstSize & (firstSize - 1)) === 0) {
    fr = firstRoot;
    sr = firstRoot;
    startIdx = 0;
  } else {
    if (proof[0].length !== 32) return false;
    fr = proof[0];
    sr = proof[0];
    startIdx = 1;
  }

  for (let i = startIdx; i < proof.length; i += 1) {
    const c = proof[i];
    if (c.length !== 32 || sn === 0) return false;
    if ((fn & 1) === 1 || fn === sn) {
      fr = await hashChildren(c, fr);
      sr = await hashChildren(c, sr);
      while ((fn & 1) === 0 && fn !== 0) {
        fn >>= 1;
        sn >>= 1;
      }
    } else {
      sr = await hashChildren(sr, c);
    }
    fn >>= 1;
    sn >>= 1;
  }

  return sn === 0 && bytesEqual(fr, firstRoot) && bytesEqual(sr, secondRoot);
}

// ---------------------------------------------------------------------------
// Ed25519 Prime-Subgroup [L]A == O & Coset-Torsion Guard (EYLEM-61419)
// ---------------------------------------------------------------------------
export const ED25519_P = (1n << 255n) - 19n;
export const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;
export const ED25519_COFACTOR = 8;
export const ED25519_TORSION8_HEX: ReadonlyArray<string> = [
  "0100000000000000000000000000000000000000000000000000000000000000",
  "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
  "0000000000000000000000000000000000000000000000000000000000000000",
  "0000000000000000000000000000000000000000000000000000000000000080",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
  "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
  "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
];

type ExtPoint = readonly [bigint, bigint, bigint, bigint];

function modPowP(base: bigint, exp: bigint): bigint {
  let res = 1n;
  let b = ((base % ED25519_P) + ED25519_P) % ED25519_P;
  let e = exp;
  while (e > 0n) {
    if ((e & 1n) === 1n) res = (res * b) % ED25519_P;
    b = (b * b) % ED25519_P;
    e >>= 1n;
  }
  return res;
}

function modInvP(x: bigint): bigint {
  return modPowP(x, ED25519_P - 2n);
}

const ED_D = ((ED25519_P - 121665n) * modInvP(121666n)) % ED25519_P;
const ED_SQRT_M1 = modPowP(2n, (ED25519_P - 1n) / 4n);
const ED_NEUTRAL: ExtPoint = [0n, 1n, 1n, 0n];

function edAddPt(p1: ExtPoint, p2: ExtPoint): ExtPoint {
  const a = ((p1[1] - p1[0] + ED25519_P) * (p2[1] - p2[0] + ED25519_P)) % ED25519_P;
  const b = ((p1[1] + p1[0]) * (p2[1] + p2[0])) % ED25519_P;
  const c = (((2n * ED_D) % ED25519_P) * ((p1[3] * p2[3]) % ED25519_P)) % ED25519_P;
  const d = (2n * p1[2] * p2[2]) % ED25519_P;
  const e = (b - a + ED25519_P) % ED25519_P;
  const f = (d - c + ED25519_P) % ED25519_P;
  const g = (d + c) % ED25519_P;
  const h = (b + a) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edDoublePt(pt: ExtPoint): ExtPoint {
  const a = (pt[0] * pt[0]) % ED25519_P;
  const b = (pt[1] * pt[1]) % ED25519_P;
  const c = (2n * pt[2] * pt[2]) % ED25519_P;
  const h = (a + b) % ED25519_P;
  const xy = (pt[0] + pt[1]) % ED25519_P;
  const e = (h - ((xy * xy) % ED25519_P) + ED25519_P) % ED25519_P;
  const g = (a - b + ED25519_P) % ED25519_P;
  const f = (c + g) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edScalarMultPt(pt: ExtPoint, scalar: bigint): ExtPoint {
  let acc: ExtPoint = ED_NEUTRAL;
  let addend: ExtPoint = pt;
  let n = scalar;
  while (n > 0n) {
    if ((n & 1n) === 1n) acc = edAddPt(acc, addend);
    addend = edDoublePt(addend);
    n >>= 1n;
  }
  return acc;
}

function edIsIdentityPt(pt: ExtPoint): boolean {
  return (pt[0] % ED25519_P) === 0n && ((pt[1] - pt[2] + ED25519_P) % ED25519_P) === 0n;
}

function edEncodePt(pt: ExtPoint): Uint8Array {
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

function edDecodeStrictPt(raw: Uint8Array): ExtPoint | null {
  if (raw.length !== 32) return null;
  const sign = (raw[31] >> 7) & 1;
  let y = 0n;
  for (let i = 31; i >= 0; i -= 1) {
    const b = i === 31 ? (raw[i] & 0x7f) : raw[i];
    y = (y << 8n) | BigInt(b);
  }
  if (y >= ED25519_P) return null;
  const y2 = (y * y) % ED25519_P;
  const u = (y2 - 1n + ED25519_P) % ED25519_P;
  const v = (ED_D * y2 + 1n) % ED25519_P;
  const x2 = (u * modInvP(v)) % ED25519_P;
  let x: bigint;
  if (x2 === 0n) {
    if (sign === 1) return null;
    x = 0n;
  } else {
    x = modPowP(x2, (ED25519_P + 3n) / 8n);
    if ((x * x) % ED25519_P !== x2) {
      x = (x * ED_SQRT_M1) % ED25519_P;
      if ((x * x) % ED25519_P !== x2) return null;
    }
    if (Number(x & 1n) !== sign) x = ED25519_P - x;
  }
  const lhs = (ED25519_P - ((x * x) % ED25519_P) + y2) % ED25519_P;
  const rhs = (1n + (((ED_D * x) % ED25519_P) * ((x * y2) % ED25519_P))) % ED25519_P;
  if (lhs !== rhs) return null;
  return [x, y, 1n, (x * y) % ED25519_P];
}

export function cosetTorsionIndex(pubkey32: Uint8Array): number | null {
  const pt = edDecodeStrictPt(pubkey32);
  if (pt === null) return null;
  const qPt = edScalarMultPt(pt, ED25519_L);
  const tPt = edAddPt(edDoublePt(edDoublePt(qPt)), qPt);
  const tHex = bytesToHex(edEncodePt(tPt));
  const idx = ED25519_TORSION8_HEX.indexOf(tHex);
  return idx >= 0 ? idx : null;
}

export function verifyPrimeSubgroupKey(pubkey32: Uint8Array): boolean {
  if (pubkey32.length !== 32) return false;
  const pt = edDecodeStrictPt(pubkey32);
  return pt !== null && !edIsIdentityPt(pt) && edIsIdentityPt(edScalarMultPt(pt, ED25519_L));
}

export function verifyPrimeSubgroupR(r32: Uint8Array): boolean {
  if (r32.length !== 32) return false;
  const pt = edDecodeStrictPt(r32);
  return pt !== null && edIsIdentityPt(edScalarMultPt(pt, ED25519_L));
}

// ---------------------------------------------------------------------------
// WebCrypto API Ed25519 Keypair, Canonical STH Signing & Verification
// ---------------------------------------------------------------------------
export function canonicalSthMessage(
  epochLabel: string,
  treeSize: number,
  txTimeMs: number,
  validTimeMs: number,
  rootHashHex: string,
  anchorT0RootHex: string = ""
): Uint8Array {
  // Exact key order matching Python json.dumps(..., sort_keys=True, separators=(',', ':'))
  const jsonText =
    "{\"anchor_t0_root_hex\":" +
    JSON.stringify(anchorT0RootHex) +
    ",\"epoch_label\":" +
    JSON.stringify(epochLabel) +
    ",\"root_hash_hex\":" +
    JSON.stringify(rootHashHex) +
    ",\"schema\":\"proofgate.rfc6962.sth.v1\"" +
    ",\"tree_size\":" +
    String(treeSize) +
    ",\"tx_time_ms\":" +
    String(txTimeMs) +
    ",\"valid_time_ms\":" +
    String(validTimeMs) +
    "}";
  return new TextEncoder().encode(jsonText);
}

export async function generateEd25519KeyPair(): Promise<CryptoKeyPair> {
  const kp = await (await getWebCryptoSubtle()).generateKey(
    { name: "Ed25519" },
    true,
    ["sign", "verify"]
  );
  return kp as CryptoKeyPair;
}

export async function exportPublicKeyHex(publicKey: CryptoKey): Promise<string> {
  const raw = await (await getWebCryptoSubtle()).exportKey("raw", publicKey);
  return bytesToHex(new Uint8Array(raw));
}

export async function importEd25519PublicKeyHex(pubHex: string): Promise<CryptoKey> {
  return (await getWebCryptoSubtle()).importKey(
    "raw",
    hexToBytes(pubHex),
    { name: "Ed25519" },
    true,
    ["verify"]
  );
}

export async function signTreeHeadWebCrypto(
  keyPair: CryptoKeyPair,
  tree: RFC6962MerkleTree,
  epochLabel: string,
  txTimeMs: number,
  validTimeMs: number,
  anchorT0RootHex: string = ""
): Promise<SignedTreeHead> {
  const msg = canonicalSthMessage(
    epochLabel,
    tree.size,
    txTimeMs,
    validTimeMs,
    tree.rootHex,
    anchorT0RootHex
  );
  const sigBuf = await (await getWebCryptoSubtle()).sign({ name: "Ed25519" }, keyPair.privateKey, msg);
  const pubHex = await exportPublicKeyHex(keyPair.publicKey);
  return {
    epoch_label: epochLabel,
    tree_size: tree.size,
    tx_time_ms: txTimeMs,
    valid_time_ms: validTimeMs,
    root_hash_hex: tree.rootHex,
    public_key_hex: pubHex,
    signature_hex: bytesToHex(new Uint8Array(sigBuf)),
    anchor_t0_root_hex: anchorT0RootHex,
  };
}

export async function verifyTreeHeadWebCrypto(sth: SignedTreeHead): Promise<boolean> {
  try {
    const pubBytes = hexToBytes(sth.public_key_hex);
    const sigBytes = hexToBytes(sth.signature_hex);
    if (pubBytes.length !== 32 || sigBytes.length !== 64) return false;
    let sScalar = 0n;
    for (let i = 63; i >= 32; i -= 1) {
      sScalar = (sScalar << 8n) | BigInt(sigBytes[i]);
    }
    if (sScalar >= ED25519_L) return false;
    if (!verifyPrimeSubgroupKey(pubBytes)) return false;
    if (!verifyPrimeSubgroupR(sigBytes.subarray(0, 32))) return false;
    const pubKey = await importEd25519PublicKeyHex(sth.public_key_hex);
    const msg = canonicalSthMessage(
      sth.epoch_label,
      sth.tree_size,
      sth.tx_time_ms,
      sth.valid_time_ms,
      sth.root_hash_hex,
      sth.anchor_t0_root_hex
    );
    const subtle = await getWebCryptoSubtle();
    return await subtle.verify(
      { name: "Ed25519" },
      pubKey,
      sigBytes,
      msg
    );
  } catch {
    return false;
  }
}

export async function verifyChronoHypermemCrossCheck(
  sthT0: SignedTreeHead,
  sthT1: SignedTreeHead,
  pinnedT0RootHex: string,
  consistencyProofHex: ReadonlyArray<string>
): Promise<ChronoCrossCheckResult> {
  let t0SubOk = false;
  let t1SubOk = false;
  try {
    t0SubOk = verifyPrimeSubgroupKey(hexToBytes(sthT0.public_key_hex));
    t1SubOk = verifyPrimeSubgroupKey(hexToBytes(sthT1.public_key_hex));
  } catch {
    t0SubOk = false;
    t1SubOk = false;
  }
  const checks: Record<string, boolean> = {
    ledger_anchor_match: sthT0.root_hash_hex === pinnedT0RootHex,
    t1_anchors_t0_root: sthT1.anchor_t0_root_hex === sthT0.root_hash_hex,
    monotonic_tx_time: sthT1.tx_time_ms > sthT0.tx_time_ms,
    monotonic_tree_size: sthT1.tree_size >= sthT0.tree_size && sthT0.tree_size > 0,
    separation_distinct_keys: sthT0.public_key_hex !== sthT1.public_key_hex,
    subgroup_keys_valid: t0SubOk && t1SubOk,
    sig_t0_valid: t0SubOk ? await verifyTreeHeadWebCrypto(sthT0) : false,
    sig_t1_valid: t1SubOk ? await verifyTreeHeadWebCrypto(sthT1) : false,
    consistency_proof_valid: false,
  };

  if (!checks.ledger_anchor_match) {
    return {
      accepted: false,
      code: "LEDGER_ANCHOR_EQUIVOCATION",
      reason: "t=0 STH root diverges from pinned CHRONO-HYPERMEM ledger anchor",
      checks,
    };
  }
  if (!checks.monotonic_tx_time || !checks.monotonic_tree_size) {
    return {
      accepted: false,
      code: "MONOTONICITY_VIOLATION",
      reason: "Bitemporal tx_time_ms must strictly increase and tree_size must not shrink",
      checks,
    };
  }
  if (!checks.separation_distinct_keys) {
    return {
      accepted: false,
      code: "SEPARATION_KEY_COLLISION",
      reason: "Okafor Separation violated: t=0 prover and t=1 verifier share Ed25519 key",
      checks,
    };
  }
  if (!checks.subgroup_keys_valid) {
    return {
      accepted: false,
      code: "SUBGROUP_KEY_REJECTED",
      reason: "Ed25519 public key failed [L]A == O prime-subgroup admission (torsion/coset key)",
      checks,
    };
  }
  if (!checks.sig_t0_valid || !checks.sig_t1_valid) {
    return {
      accepted: false,
      code: "INVALID_ED25519_SIGNATURE",
      reason: "WebCrypto Ed25519 STH signature verification failed",
      checks,
    };
  }
  if (!checks.t1_anchors_t0_root) {
    return {
      accepted: false,
      code: "MISSING_T0_CHAIN_ANCHOR",
      reason: "t=1 STH does not commit to t=0 Merkle root hash",
      checks,
    };
  }

  const proofBytes = consistencyProofHex.map((h) => hexToBytes(h));
  if (sthT0.tree_size === sthT1.tree_size) {
    const sameOk = proofBytes.length === 0 && sthT0.root_hash_hex === sthT1.root_hash_hex;
    checks.consistency_proof_valid = sameOk;
    if (!sameOk) {
      return {
        accepted: false,
        code: "ROOT_MISMATCH_SAME_SIZE",
        reason: "Retroactive tampering detected between t=0 and t=1 at identical tree_size",
        checks,
      };
    }
  } else {
    const consOk = await verifyConsistencyProof(
      sthT0.tree_size,
      sthT1.tree_size,
      hexToBytes(sthT0.root_hash_hex),
      hexToBytes(sthT1.root_hash_hex),
      proofBytes
    );
    checks.consistency_proof_valid = consOk;
    if (!consOk) {
      return {
        accepted: false,
        code: "CONSISTENCY_PROOF_FAILED",
        reason: "Retroactive history rewrite detected by RFC 6962 consistency proof",
        checks,
      };
    }
  }

  return {
    accepted: true,
    code: "CHRONO_CROSS_CHECK_PASS",
    reason: "t=0 and t=1 Merkle roots, WebCrypto Ed25519 STHs, and RFC 6962 consistency verified",
    checks,
  };
}

// ---------------------------------------------------------------------------
// Deterministic 1000-Theorem .olean WebCrypto Benchmark & CLI Self-Test
// ---------------------------------------------------------------------------
export async function generateSyntheticOleanPayloads(count: number): Promise<Uint8Array[]> {
  const enc = new TextEncoder();
  const header = new Uint8Array([0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x00, 0x04, 0x24, 0x00]);
  const out: Uint8Array[] = [];
  for (let i = 0; i < count; i += 1) {
    const idxStr = String(i).padStart(4, "0");
    const suffix = enc.encode("ProofGate.Benchmark.Thm_" + idxStr + "|trust=0|sorry=0|axioms=none");
    out.push(await sha256(concatBytes([header, suffix])));
  }
  return out;
}

export async function run1000TheoremBenchmarkWebCrypto(count: number = 1000): Promise<Record<string, unknown>> {
  const payloads = await generateSyntheticOleanPayloads(count);

  const tBuild0 = performance.now();
  const tree = await RFC6962MerkleTree.build(payloads);
  const buildMs = performance.now() - tBuild0;

  const proofs: Uint8Array[][] = [];
  const genTimesUs: number[] = [];
  for (let i = 0; i < count; i += 1) {
    const t0 = performance.now();
    const p = tree.inclusionProof(i);
    genTimesUs.push((performance.now() - t0) * 1000);
    proofs.push(p);
  }

  const verifyTimesUs: number[] = [];
  let allVerified = true;
  for (let i = 0; i < count; i += 1) {
    const t0 = performance.now();
    const ok = await verifyInclusionProof(payloads[i], i, count, proofs[i], tree.root);
    verifyTimesUs.push((performance.now() - t0) * 1000);
    if (!ok) allVerified = false;
  }

  const lengths = proofs.map((p) => p.length);
  const minLen = Math.min(...lengths);
  const maxLen = Math.max(...lengths);
  const meanLen = lengths.reduce((a, b) => a + b, 0) / lengths.length;
  const sortedVer = [...verifyTimesUs].sort((a, b) => a - b);
  const medianVer = sortedVer[Math.floor(sortedVer.length / 2)];
  const p95Ver = sortedVer[Math.floor(0.95 * (sortedVer.length - 1))];
  const p99Ver = sortedVer[Math.floor(0.99 * (sortedVer.length - 1))];
  const meanVer = verifyTimesUs.reduce((a, b) => a + b, 0) / verifyTimesUs.length;
  const totalVerMs = verifyTimesUs.reduce((a, b) => a + b, 0) / 1000;
  const totalGenMs = genTimesUs.reduce((a, b) => a + b, 0) / 1000;

  // WebCrypto Ed25519 t=0 and t=1 keypairs (Okafor Separation)
  const kpGen = await generateEd25519KeyPair();
  const kpVer = await generateEd25519KeyPair();

  const tSign0 = performance.now();
  const sthT0 = await signTreeHeadWebCrypto(
    kpGen,
    tree,
    "t0_generation",
    1795970400000,
    1795970400000,
    ""
  );
  const signMs = performance.now() - tSign0;

  const tVer0 = performance.now();
  const sthOk = await verifyTreeHeadWebCrypto(sthT0);
  const verifySigMs = performance.now() - tVer0;

  // CHRONO-HYPERMEM t=0 vs t=1 honest append (+50 theorems) and tampered rewrite
  const extendedPayloads = await generateSyntheticOleanPayloads(count + 50);
  const treeT1Honest = await RFC6962MerkleTree.build(extendedPayloads);
  const sthT1Honest = await signTreeHeadWebCrypto(
    kpVer,
    treeT1Honest,
    "t1_verification",
    1795970460000,
    1795970460000,
    sthT0.root_hash_hex
  );
  const consProofHonest = treeT1Honest.consistencyProof(count).map((h) => bytesToHex(h));
  const honestCross = await verifyChronoHypermemCrossCheck(
    sthT0,
    sthT1Honest,
    sthT0.root_hash_hex,
    consProofHonest
  );

  // Tampered t=1: mutate theorem 42 in historical prefix before t=1 build
  const tamperedPayloads = extendedPayloads.map((p, idx) => {
    if (idx !== 42) return p;
    const copy = new Uint8Array(p);
    copy[0] ^= 0x01;
    return copy;
  });
  const treeT1Tampered = await RFC6962MerkleTree.build(tamperedPayloads);
  const sthT1Tampered = await signTreeHeadWebCrypto(
    kpVer,
    treeT1Tampered,
    "t1_verification",
    1795970460000,
    1795970460000,
    sthT0.root_hash_hex
  );
  const consProofTampered = treeT1Tampered.consistencyProof(count).map((h) => bytesToHex(h));
  const tamperedCross = await verifyChronoHypermemCrossCheck(
    sthT0,
    sthT1Tampered,
    sthT0.root_hash_hex,
    consProofTampered
  );

  return {
    runtime: "WebCrypto API (globalThis.crypto.subtle)",
    theorem_count: count,
    root_hash_hex: tree.rootHex,
    all_inclusion_proofs_verified: allVerified,
    sth_ed25519_verified: sthOk,
    tree_build_ms: Number(buildMs.toFixed(3)),
    proof_hash_count_min: minLen,
    proof_hash_count_max: maxLen,
    proof_hash_count_mean: Number(meanLen.toFixed(4)),
    proof_raw_bytes_max: maxLen * 32,
    proof_raw_bytes_mean: Number((meanLen * 32).toFixed(2)),
    proof_gen_total_ms: Number(totalGenMs.toFixed(3)),
    proof_verify_total_ms: Number(totalVerMs.toFixed(3)),
    proof_verify_mean_us: Number(meanVer.toFixed(3)),
    proof_verify_median_us: Number(medianVer.toFixed(3)),
    proof_verify_p95_us: Number(p95Ver.toFixed(3)),
    proof_verify_p99_us: Number(p99Ver.toFixed(3)),
    ed25519_webcrypto_sign_ms: Number(signMs.toFixed(3)),
    ed25519_webcrypto_verify_ms: Number(verifySigMs.toFixed(3)),
    chrono_honest_append_check: honestCross.code,
    chrono_honest_append_accepted: honestCross.accepted,
    chrono_tampered_prefix_check: tamperedCross.code,
    chrono_tampered_prefix_accepted: tamperedCross.accepted,
    webcrypto_signed_sth_t0: sthT0,
  };
}

async function mainCli(): Promise<void> {
  const proc = (globalThis as unknown as { process?: { argv: string[] } }).process;
  const argv = proc ? proc.argv.slice(2) : [];
  const verifyIdx = argv.indexOf("--verify-python-bundle");
  const report = await run1000TheoremBenchmarkWebCrypto(1000);

  if (verifyIdx !== -1 && argv[verifyIdx + 1]) {
    const fs = await import("node:fs");
    const raw = fs.readFileSync(argv[verifyIdx + 1], "utf-8");
    const pyBundle = JSON.parse(raw) as {
      root_hash_hex: string;
      theorem_count: number;
      sth_sample: SignedTreeHead;
      sample_leaf_0: { olean_sha256: string; proof_hex: string[] };
    };
    const rootMatch = pyBundle.root_hash_hex === report.root_hash_hex;
    const pySthVerifiedByWebCrypto = await verifyTreeHeadWebCrypto(pyBundle.sth_sample);
    const pyLeaf0VerifiedByWebCrypto = await verifyInclusionProof(
      hexToBytes(pyBundle.sample_leaf_0.olean_sha256),
      0,
      pyBundle.theorem_count,
      pyBundle.sample_leaf_0.proof_hex.map((h) => hexToBytes(h)),
      hexToBytes(pyBundle.root_hash_hex)
    );
    report.cross_lang_python_to_webcrypto = {
      root_hash_bit_exact_match: rootMatch,
      python_ed25519_sth_verified_by_webcrypto: pySthVerifiedByWebCrypto,
      python_leaf0_inclusion_verified_by_webcrypto: pyLeaf0VerifiedByWebCrypto,
    };
  }
  console.log(JSON.stringify(report, null, 2));
}

if (typeof (globalThis as unknown as { process?: unknown }).process !== "undefined") {
  const proc = (globalThis as unknown as { process: { argv: string[] } }).process;
  if (proc.argv[1] && proc.argv[1].endsWith("rfc6962_olean_merkle_webcrypto.ts")) {
    mainCli().catch((err) => {
      console.error(err);
      (globalThis as unknown as { process: { exit: (c: number) => void } }).process.exit(1);
    });
  }
}
