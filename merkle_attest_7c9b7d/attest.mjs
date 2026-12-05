#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 AlpLab Research
// SPDX-License-Identifier: MIT
/**
 * ProofGate Merkle + Ed25519 Attestation Generator (Node 20+ WebCrypto)
 * Version 1.1.0: Computes SHA-256 hashes of 3 artifacts (model_weights, tool_manifest, prompt),
 * builds a domain-separated Merkle tree (0x00 leaf / 0x01 internal node),
 * and signs canonical { version, signatureAlgorithm, publicKeyJwk, root, manifest, signedAt }
 * with Ed25519 via WebCrypto so both signer identity and timestamp are cryptographically bound.
 */
import { readFile, writeFile } from "node:fs/promises";
import { basename, resolve } from "node:path";
import { webcrypto } from "node:crypto";

const subtle = (globalThis.crypto ?? webcrypto).subtle;
export const ATTESTATION_VERSION = "1.1.0";
export function isIsoUtcTimestamp(s) {
  if (typeof s !== "string" || !s.endsWith("Z") || s.length < 20 || s.length > 24) return false;
  if (s[4] !== "-" || s[7] !== "-" || s[10] !== "T" || s[13] !== ":" || s[16] !== ":") return false;
  const ms = Date.parse(s);
  return Number.isFinite(ms);
}

export function toHex(bytes) {
  return Array.from(new Uint8Array(bytes), (b) => b.toString(16).padStart(2, "0")).join("");
}

export function fromHex(hex) {
  if (typeof hex !== "string" || hex.length % 2 !== 0 || /[^0-9a-fA-F]/.test(hex)) {
    throw new Error("Invalid hex string");
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function canonicalJson(value) {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value)) return "[" + value.map(canonicalJson).join(",") + "]";
  const keys = Object.keys(value).sort();
  return "{" + keys.map((k) => JSON.stringify(k) + ":" + canonicalJson(value[k])).join(",") + "}";
}

export function buildSignedPayload({ version, signatureAlgorithm, publicKeyJwk, root, manifest, signedAt }) {
  return {
    version,
    signatureAlgorithm,
    publicKeyJwk,
    root,
    manifest,
    signedAt,
  };
}

export async function sha256Bytes(data) {
  const digest = await subtle.digest("SHA-256", data);
  return new Uint8Array(digest);
}

export async function hashLeaf(rawSha256Bytes) {
  const buf = new Uint8Array(1 + rawSha256Bytes.length);
  buf[0] = 0x00;
  buf.set(rawSha256Bytes, 1);
  return sha256Bytes(buf);
}

export async function hashNode(leftBytes, rightBytes) {
  const buf = new Uint8Array(1 + leftBytes.length + rightBytes.length);
  buf[0] = 0x01;
  buf.set(leftBytes, 1);
  buf.set(rightBytes, 1 + leftBytes.length);
  return sha256Bytes(buf);
}

export async function buildThreeLeafMerkle(leafBytes) {
  if (leafBytes.length !== 3) {
    throw new Error("Expected exactly 3 artifacts, got " + leafBytes.length);
  }
  const [L0, L1, L2] = leafBytes;
  const node01 = await hashNode(L0, L1);
  const root = await hashNode(node01, L2);
  const proofs = [
    [
      { side: "right", sibling: toHex(L1) },
      { side: "right", sibling: toHex(L2) },
    ],
    [
      { side: "left", sibling: toHex(L0) },
      { side: "right", sibling: toHex(L2) },
    ],
    [
      { side: "left", sibling: toHex(node01) },
    ],
  ];
  return { rootHex: toHex(root), node01Hex: toHex(node01), proofs };
}

export async function createAttestation(artifactSpecs, existingKeyPair = null, options = {}) {
  const entries = [];
  const leafBytes = [];
  for (const spec of artifactSpecs) {
    const raw = await readFile(spec.path);
    const rawHash = await sha256Bytes(raw);
    const leafHash = await hashLeaf(rawHash);
    leafBytes.push(leafHash);
    entries.push({
      role: spec.role,
      path: spec.path,
      filename: basename(spec.path),
      sizeBytes: raw.byteLength,
      sha256: toHex(rawHash),
      leafHash: toHex(leafHash),
    });
  }

  const { rootHex, proofs } = await buildThreeLeafMerkle(leafBytes);
  const manifest = {
    schema: "proofgate.attestation.manifest/v1",
    hashAlgorithm: "SHA-256",
    domainSeparation: { leafPrefix: "0x00", nodePrefix: "0x01" },
    artifacts: entries.map((e, i) => ({ ...e, merkleProof: proofs[i] })),
  };

  const keyPair =
    existingKeyPair ??
    (await subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]));
  const publicKeyJwk = await subtle.exportKey("jwk", keyPair.publicKey);
  const signedAt = typeof options.signedAt === "string" ? options.signedAt : new Date().toISOString();
  if (!isIsoUtcTimestamp(signedAt)) {
    throw new Error("Invalid ISO-8601 UTC signedAt timestamp: " + signedAt);
  }

  const signatureAlgorithm = "Ed25519";
  const signedPayload = buildSignedPayload({
    version: ATTESTATION_VERSION,
    signatureAlgorithm,
    publicKeyJwk,
    root: rootHex,
    manifest,
    signedAt,
  });
  const payloadBytes = new TextEncoder().encode(canonicalJson(signedPayload));
  const signature = await subtle.sign({ name: "Ed25519" }, keyPair.privateKey, payloadBytes);

  const attestation = {
    version: ATTESTATION_VERSION,
    signatureAlgorithm,
    publicKeyJwk,
    root: rootHex,
    manifest,
    signedAt,
    signatureHex: toHex(signature),
  };
  return { attestation, keyPair };
}

function parseArgs(argv) {
  const args = {};
  for (let i = 2; i < argv.length; i++) {
    if (argv[i].startsWith("--")) {
      const key = argv[i].slice(2);
      args[key] = argv[i + 1];
      i++;
    }
  }
  return args;
}

if (import.meta.url === "file://" + process.argv[1]) {
  const args = parseArgs(process.argv);
  const weightsPath = args.weights || resolve("sample_artifacts/model_weights.bin");
  const manifestPath = args.manifest || resolve("sample_artifacts/tool_manifest.json");
  const promptPath = args.prompt || resolve("sample_artifacts/prompt.txt");
  const outPath = args.out || resolve("attestation.json");
  const trustedKeyOut = args["trusted-key-out"] || null;

  const t0 = performance.now();
  const { attestation } = await createAttestation([
    { role: "model_weights", path: weightsPath },
    { role: "tool_manifest", path: manifestPath },
    { role: "prompt", path: promptPath },
  ]);
  const jsonText = JSON.stringify(attestation, null, 2) + "\n";
  await writeFile(outPath, jsonText, "utf8");
  if (trustedKeyOut) {
    await writeFile(trustedKeyOut, JSON.stringify(attestation.publicKeyJwk, null, 2) + "\n", "utf8");
  }
  const elapsedMs = +(performance.now() - t0).toFixed(3);

  console.log(
    JSON.stringify({
      status: "ATTESTED",
      version: attestation.version,
      outPath,
      trustedKeyOut,
      root: attestation.root,
      signedAt: attestation.signedAt,
      sizeBytes: Buffer.byteLength(jsonText, "utf8"),
      elapsedMs,
    })
  );
}
