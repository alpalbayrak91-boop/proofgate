#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 AlpLab Research
// SPDX-License-Identifier: MIT
/**
 * ProofGate Merkle + Ed25519 Attestation Verifier (Node 20+ WebCrypto)
 * Version 1.1.0: Fail-closed verifier that:
 *  1. Requires schema version 1.1.0 (rejecting legacy v1.0.0 with unsigned signedAt/publicKeyJwk).
 *  2. Pins signer identity against trustedPublicKeyJwks via constant-time timingSafeEqual (fail-closed by default).
 *  3. Verifies Ed25519 signature over canonical { version, signatureAlgorithm, publicKeyJwk, root, manifest, signedAt }.
 *  4. Validates ISO-8601 UTC signedAt format and optional freshness bounds (maxAgeMs, maxFutureSkewMs).
 *  5. Recomputes SHA-256 leaf hashes, Merkle paths, and 3-leaf Merkle root.
 */
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { timingSafeEqual, webcrypto } from "node:crypto";
import {
  ATTESTATION_VERSION,
  isIsoUtcTimestamp,
  buildSignedPayload,
  buildThreeLeafMerkle,
  canonicalJson,
  fromHex,
  hashLeaf,
  hashNode,
  sha256Bytes,
  toHex,
} from "./attest.mjs";

const subtle = (globalThis.crypto ?? webcrypto).subtle;

export async function evalMerklePath(leafHex, proofSteps) {
  let acc = fromHex(leafHex);
  for (const step of proofSteps) {
    const sib = fromHex(step.sibling);
    if (step.side === "left") {
      acc = await hashNode(sib, acc);
    } else if (step.side === "right") {
      acc = await hashNode(acc, sib);
    } else {
      throw new Error("Invalid Merkle proof side: " + step.side);
    }
  }
  return toHex(acc);
}

function extractEd25519X(entry) {
  if (typeof entry === "string" && entry.length > 0) {
    return entry;
  }
  if (
    entry &&
    typeof entry === "object" &&
    entry.kty === "OKP" &&
    entry.crv === "Ed25519" &&
    typeof entry.x === "string" &&
    entry.x.length > 0
  ) {
    return entry.x;
  }
  return null;
}

function constantTimeStringEqual(a, b) {
  const ba = Buffer.from(a, "utf8");
  const bb = Buffer.from(b, "utf8");
  if (ba.length !== bb.length) return false;
  return timingSafeEqual(ba, bb);
}

export function isSignerTrusted(publicKeyJwk, trustedList) {
  const candidateX = extractEd25519X(publicKeyJwk);
  if (!candidateX || !Array.isArray(trustedList) || trustedList.length === 0) {
    return false;
  }
  let matched = false;
  for (const item of trustedList) {
    const trustedX = extractEd25519X(item);
    if (trustedX && constantTimeStringEqual(candidateX, trustedX)) {
      matched = true;
    }
  }
  return matched;
}

export async function verifyAttestationObject(attestation, options = {}) {
  const errors = [];
  if (!attestation || !attestation.manifest || !Array.isArray(attestation.manifest.artifacts)) {
    return { ok: false, errors: ["Malformed attestation structure"] };
  }
  if (attestation.manifest.artifacts.length !== 3) {
    return { ok: false, errors: ["Expected 3 artifacts, found " + attestation.manifest.artifacts.length] };
  }
  if (attestation.version !== ATTESTATION_VERSION) {
    errors.push(
      "Unsupported or legacy attestation version (unsigned timestamp/signer): expected " +
        ATTESTATION_VERSION +
        ", got " +
        String(attestation.version)
    );
  }
  if (attestation.signatureAlgorithm !== "Ed25519") {
    errors.push("Unsupported signatureAlgorithm: " + String(attestation.signatureAlgorithm));
  }

  // Timestamp syntax & optional freshness window checks
  let parsedSignedAtMs = NaN;
  if (!isIsoUtcTimestamp(attestation.signedAt)) {
    errors.push("Missing or invalid ISO-8601 UTC signedAt timestamp");
  } else {
    parsedSignedAtMs = Date.parse(attestation.signedAt);
    if (!Number.isFinite(parsedSignedAtMs)) {
      errors.push("Unparseable signedAt timestamp");
    } else {
      const nowMs = typeof options.nowMs === "number" ? options.nowMs : Date.now();
      if (typeof options.maxAgeMs === "number" && options.maxAgeMs >= 0) {
        if (nowMs - parsedSignedAtMs > options.maxAgeMs) {
          errors.push("Attestation signedAt exceeds maxAgeMs policy");
        }
      }
      if (typeof options.maxFutureSkewMs === "number" && options.maxFutureSkewMs >= 0) {
        if (parsedSignedAtMs - nowMs > options.maxFutureSkewMs) {
          errors.push("Attestation signedAt exceeds maxFutureSkewMs policy");
        }
      }
    }
  }

  // Trusted signer pinning (fail-closed by default)
  const allowUntrustedSelfSigned = options.allowUntrustedSelfSigned === true;
  const trustedList = [];
  if (Array.isArray(options.trustedPublicKeyJwks)) {
    trustedList.push(...options.trustedPublicKeyJwks);
  }
  if (options.expectedPublicKeyJwk !== undefined && options.expectedPublicKeyJwk !== null) {
    trustedList.push(options.expectedPublicKeyJwk);
  }
  if (!allowUntrustedSelfSigned) {
    if (trustedList.length === 0) {
      errors.push("Untrusted signer: no trustedPublicKeyJwks provided (fail-closed)");
    } else if (!isSignerTrusted(attestation.publicKeyJwk, trustedList)) {
      errors.push("Untrusted signer: publicKeyJwk is not in trustedPublicKeyJwks");
    }
  }

  // Ed25519 signature over canonical signedPayload (binding version, alg, publicKeyJwk, root, manifest, signedAt)
  try {
    const publicKey = await subtle.importKey(
      "jwk",
      attestation.publicKeyJwk,
      { name: "Ed25519" },
      false,
      ["verify"]
    );
    const signedPayload = buildSignedPayload({
      version: attestation.version,
      signatureAlgorithm: attestation.signatureAlgorithm,
      publicKeyJwk: attestation.publicKeyJwk,
      root: attestation.root,
      manifest: attestation.manifest,
      signedAt: attestation.signedAt,
    });
    const payloadBytes = new TextEncoder().encode(canonicalJson(signedPayload));
    const sigBytes = fromHex(attestation.signatureHex);
    const sigValid = await subtle.verify({ name: "Ed25519" }, publicKey, sigBytes, payloadBytes);
    if (!sigValid) {
      errors.push("Ed25519 signature verification failed");
    }
  } catch (err) {
    errors.push("Ed25519 verification error: " + err.message);
  }

  const recomputedLeaves = [];
  for (const art of attestation.manifest.artifacts) {
    try {
      const raw = await readFile(art.path);
      const rawHash = await sha256Bytes(raw);
      const rawHex = toHex(rawHash);
      const leafHash = await hashLeaf(rawHash);
      const leafHex = toHex(leafHash);
      recomputedLeaves.push(leafHash);

      if (rawHex !== art.sha256) {
        errors.push("Artifact SHA-256 mismatch for " + art.role + ": expected " + art.sha256 + ", got " + rawHex);
      }
      if (leafHex !== art.leafHash) {
        errors.push("Artifact leafHash mismatch for " + art.role);
      }
      const pathRoot = await evalMerklePath(leafHex, art.merkleProof || []);
      if (pathRoot !== attestation.root) {
        errors.push("Merkle path root mismatch for " + art.role + ": got " + pathRoot);
      }
    } catch (err) {
      errors.push("Failed reading artifact " + art.role + " at " + art.path + ": " + err.message);
    }
  }

  if (recomputedLeaves.length === 3) {
    const { rootHex } = await buildThreeLeafMerkle(recomputedLeaves);
    if (rootHex !== attestation.root) {
      errors.push("Merkle root mismatch: expected " + attestation.root + ", recomputed " + rootHex);
    }
  }

  return { ok: errors.length === 0, errors };
}

function parseArgs(argv) {
  const args = {};
  for (let i = 2; i < argv.length; i++) {
    if (argv[i] === "--allow-untrusted-self-signed") {
      args["allow-untrusted-self-signed"] = true;
    } else if (argv[i].startsWith("--")) {
      const key = argv[i].slice(2);
      args[key] = argv[i + 1];
      i++;
    }
  }
  return args;
}

if (import.meta.url === "file://" + process.argv[1]) {
  const args = parseArgs(process.argv);
  const attPath = args.in || args.attestation || resolve("attestation.json");
  const t0 = performance.now();
  try {
    const raw = await readFile(attPath, "utf8");
    const attestation = JSON.parse(raw);
    const options = {
      allowUntrustedSelfSigned: args["allow-untrusted-self-signed"] === true,
      trustedPublicKeyJwks: [],
    };
    if (args["trusted-key"]) {
      const keyRaw = await readFile(args["trusted-key"], "utf8");
      const parsedKey = JSON.parse(keyRaw);
      if (Array.isArray(parsedKey)) {
        options.trustedPublicKeyJwks.push(...parsedKey);
      } else {
        options.trustedPublicKeyJwks.push(parsedKey);
      }
    }
    if (args["trusted-x"]) {
      options.trustedPublicKeyJwks.push(args["trusted-x"]);
    }
    if (args["max-age-ms"] !== undefined) {
      options.maxAgeMs = Number(args["max-age-ms"]);
    }
    if (args["max-future-skew-ms"] !== undefined) {
      options.maxFutureSkewMs = Number(args["max-future-skew-ms"]);
    }
    const result = await verifyAttestationObject(attestation, options);
    const elapsedMs = +(performance.now() - t0).toFixed(3);
    if (!result.ok) {
      console.error(JSON.stringify({ status: "REJECTED", elapsedMs, errors: result.errors }));
      process.exit(1);
    }
    console.log(JSON.stringify({ status: "VERIFIED", version: attestation.version, root: attestation.root, signedAt: attestation.signedAt, elapsedMs }));
  } catch (err) {
    console.error(JSON.stringify({ status: "REJECTED", errors: [err.message] }));
    process.exit(1);
  }
}
