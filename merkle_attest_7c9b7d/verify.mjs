#!/usr/bin/env node
// SPDX-License-Identifier: MIT
/**
 * ProofGate Merkle + Ed25519 Attestation Verifier (Node 20+ WebCrypto)
 * Recomputes SHA-256 leaf hashes, Merkle paths, Merkle root, and verifies
 * the Ed25519 signature over canonical { root, manifest }. Exits 1 on any mismatch.
 */
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { webcrypto } from "node:crypto";
import {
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

export async function verifyAttestationObject(attestation) {
  const errors = [];
  if (!attestation || !attestation.manifest || !Array.isArray(attestation.manifest.artifacts)) {
    return { ok: false, errors: ["Malformed attestation structure"] };
  }
  if (attestation.manifest.artifacts.length !== 3) {
    return { ok: false, errors: ["Expected 3 artifacts, found " + attestation.manifest.artifacts.length] };
  }

  try {
    const publicKey = await subtle.importKey(
      "jwk",
      attestation.publicKeyJwk,
      { name: "Ed25519" },
      false,
      ["verify"]
    );
    const payloadBytes = new TextEncoder().encode(
      canonicalJson({ root: attestation.root, manifest: attestation.manifest })
    );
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
  const attPath = args.in || args.attestation || resolve("attestation.json");
  const t0 = performance.now();
  try {
    const raw = await readFile(attPath, "utf8");
    const attestation = JSON.parse(raw);
    const result = await verifyAttestationObject(attestation);
    const elapsedMs = +(performance.now() - t0).toFixed(3);
    if (!result.ok) {
      console.error(JSON.stringify({ status: "REJECTED", elapsedMs, errors: result.errors }));
      process.exit(1);
    }
    console.log(JSON.stringify({ status: "VERIFIED", root: attestation.root, elapsedMs }));
  } catch (err) {
    console.error(JSON.stringify({ status: "REJECTED", errors: [err.message] }));
    process.exit(1);
  }
}
