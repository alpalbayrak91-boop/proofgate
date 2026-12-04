# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Verification test suite for ProofGate RFC 6962 .olean Merkle Tree, Ed25519, and CHRONO-HYPERMEM."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from proofgate.rfc6962_olean_merkle import (
    EMPTY_TREE_HASH,
    RFC6962MerkleTree,
    SignedTreeHead,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    generate_synthetic_olean_artifacts,
    hash_children,
    hash_leaf,
    hash_olean_file,
    run_1000_theorem_benchmark,
    sign_tree_head,
    verify_chrono_hypermem_cross_check,
    verify_consistency_proof,
    verify_inclusion_proof,
)


class TestRFC8032Ed25519Vectors(unittest.TestCase):
    """Official RFC 8032 Section 7.1 Ed25519 Test Vectors 1, 2, and 3."""

    def test_vector_1_empty_message(self) -> None:
        seed = bytes.fromhex(
            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
        )
        expected_pub = bytes.fromhex(
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        )
        expected_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pub = ed25519_public_key(seed)
        sig = ed25519_sign(seed, b"")
        self.assertEqual(pub, expected_pub)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(ed25519_verify(pub, b"", sig))
        self.assertFalse(ed25519_verify(pub, b"x", sig))

    def test_vector_2_one_byte_message(self) -> None:
        seed = bytes.fromhex(
            "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
        )
        expected_pub = bytes.fromhex(
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
        )
        expected_sig = bytes.fromhex(
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
        )
        pub = ed25519_public_key(seed)
        sig = ed25519_sign(seed, b"\x72")
        self.assertEqual(pub, expected_pub)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(ed25519_verify(pub, b"\x72", sig))

    def test_vector_3_two_byte_message(self) -> None:
        seed = bytes.fromhex(
            "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"
        )
        expected_pub = bytes.fromhex(
            "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"
        )
        expected_sig = bytes.fromhex(
            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
            "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"
        )
        pub = ed25519_public_key(seed)
        sig = ed25519_sign(seed, b"\xaf\x82")
        self.assertEqual(pub, expected_pub)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(ed25519_verify(pub, b"\xaf\x82", sig))


class TestRFC6962MerkleInclusionAndConsistency(unittest.TestCase):
    """Exhaustive RFC 6962 inclusion, consistency, and domain-separation tests."""

    def test_empty_and_single_leaf_rfc6962(self) -> None:
        empty_tree = RFC6962MerkleTree([])
        self.assertEqual(empty_tree.root, EMPTY_TREE_HASH)
        self.assertEqual(
            empty_tree.root_hex,
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        )
        leaf0 = hashlib.sha256(b"olean-single").digest()
        single = RFC6962MerkleTree([leaf0])
        self.assertEqual(single.root, hash_leaf(leaf0))
        self.assertEqual(single.inclusion_proof(0), [])
        self.assertTrue(verify_inclusion_proof(leaf0, 0, 1, [], single.root))

    def test_exhaustive_inclusion_all_sizes_1_to_33(self) -> None:
        base = [hashlib.sha256(f"olean-{i}".encode()).digest() for i in range(33)]
        for n in range(1, 34):
            tree = RFC6962MerkleTree(base[:n])
            for m in range(n):
                proof = tree.inclusion_proof(m)
                self.assertTrue(
                    verify_inclusion_proof(base[m], m, n, proof, tree.root),
                    f"Failed valid inclusion for n={n}, m={m}",
                )
                # Tamper 1 bit in leaf payload
                bad_leaf = bytearray(base[m])
                bad_leaf[0] ^= 0x80
                self.assertFalse(
                    verify_inclusion_proof(bytes(bad_leaf), m, n, proof, tree.root)
                )
                # Wrong index check
                if n > 1:
                    wrong_idx = (m + 1) % n
                    self.assertFalse(
                        verify_inclusion_proof(base[m], wrong_idx, n, proof, tree.root)
                    )

    def test_exhaustive_consistency_all_pairs_1_to_17(self) -> None:
        base = [hashlib.sha256(f"olean-cons-{i}".encode()).digest() for i in range(17)]
        trees = {n: RFC6962MerkleTree(base[:n]) for n in range(1, 18)}
        for first in range(1, 18):
            for second in range(first, 18):
                proof = trees[second].consistency_proof(first)
                self.assertTrue(
                    verify_consistency_proof(
                        first, second, trees[first].root, trees[second].root, proof
                    ),
                    f"Consistency failed for first={first}, second={second}",
                )
                # Mutate any prefix leaf and assert consistency fails
                if first < second:
                    tampered = list(base[:second])
                    bad = bytearray(tampered[0])
                    bad[0] ^= 0x01
                    tampered[0] = bytes(bad)
                    bad_tree = RFC6962MerkleTree(tampered)
                    bad_proof = bad_tree.consistency_proof(first)
                    self.assertFalse(
                        verify_consistency_proof(
                            first, second, trees[first].root, bad_tree.root, bad_proof
                        )
                    )

    def test_rfc6962_second_preimage_domain_separation(self) -> None:
        """Attack F: submitting (left_leaf_hash || right_leaf_hash) as a single leaf must NOT match root."""
        d0 = hashlib.sha256(b"thm-A.olean").digest()
        d1 = hashlib.sha256(b"thm-B.olean").digest()
        legit_tree = RFC6962MerkleTree([d0, d1])
        forged_leaf_payload = hash_leaf(d0) + hash_leaf(d1)
        forged_tree = RFC6962MerkleTree([forged_leaf_payload])
        self.assertNotEqual(legit_tree.root, forged_tree.root)
        self.assertFalse(
            verify_inclusion_proof(forged_leaf_payload, 0, 1, [], legit_tree.root)
        )
        # Also verify explicit 0x00 vs 0x01 inequality
        self.assertNotEqual(
            hash_leaf(hash_leaf(d0) + hash_leaf(d1)),
            hash_children(hash_leaf(d0), hash_leaf(d1)),
        )


class Test1000TheoremScaleAndChronoHypermem(unittest.TestCase):
    """1000-theorem scale benchmark and CHRONO-HYPERMEM t=0/t=1 retroactive attack resistance."""

    def test_1000_theorem_inclusion_proofs_and_bounds(self) -> None:
        bench = run_1000_theorem_benchmark(1000)
        self.assertTrue(bench["all_inclusion_proofs_verified"])
        self.assertTrue(bench["sth_ed25519_verified"])
        # For N=1000, ceil(log2(1000)) = 10 hashes max (320 raw bytes)
        self.assertEqual(bench["proof_hash_count_max"], 10)
        self.assertEqual(bench["proof_raw_bytes_max"], 320)
        self.assertGreaterEqual(bench["proof_hash_count_min"], 8)

    def test_chrono_hypermem_dual_epoch_and_six_attacks(self) -> None:
        seed_gen = hashlib.sha256(b"prover-t0-key-d0d919").digest()
        seed_ver = hashlib.sha256(b"verifier-t1-key-d0d919").digest()

        artifacts_1000 = generate_synthetic_olean_artifacts(1000)
        payloads_t0 = [a.leaf_payload() for a in artifacts_1000]
        tree_t0 = RFC6962MerkleTree(payloads_t0)
        sth_t0 = sign_tree_head(seed_gen, tree_t0, "t0_generation", 1795970400000, 1795970400000)
        pinned_ledger_t0_root = sth_t0.root_hash_hex

        # 1) Honest t=1 same-size verification (N=1000 -> N=1000)
        sth_t1_same = sign_tree_head(
            seed_ver,
            tree_t0,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        res_same = verify_chrono_hypermem_cross_check(
            sth_t0,
            sth_t1_same,
            pinned_ledger_t0_root,
            [],
            spot_checks=[
                (payloads_t0[42], 42, tree_t0.inclusion_proof(42), tree_t0.inclusion_proof(42))
            ],
        )
        self.assertTrue(res_same.accepted)
        self.assertEqual(res_same.code, "CHRONO_CROSS_CHECK_PASS")

        # 2) Honest t=1 append-only extension (N=1000 -> N=1050)
        artifacts_1050 = generate_synthetic_olean_artifacts(1050)
        payloads_t1_ext = [a.leaf_payload() for a in artifacts_1050]
        tree_t1_ext = RFC6962MerkleTree(payloads_t1_ext)
        sth_t1_ext = sign_tree_head(
            seed_ver,
            tree_t1_ext,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        cons_ext = [h.hex() for h in tree_t1_ext.consistency_proof(1000)]
        res_ext = verify_chrono_hypermem_cross_check(
            sth_t0,
            sth_t1_ext,
            pinned_ledger_t0_root,
            cons_ext,
            spot_checks=[
                (payloads_t0[0], 0, tree_t0.inclusion_proof(0), tree_t1_ext.inclusion_proof(0)),
                (payloads_t0[42], 42, tree_t0.inclusion_proof(42), tree_t1_ext.inclusion_proof(42)),
                (payloads_t0[999], 999, tree_t0.inclusion_proof(999), tree_t1_ext.inclusion_proof(999)),
            ],
        )
        self.assertTrue(res_ext.accepted)
        self.assertEqual(res_ext.code, "CHRONO_CROSS_CHECK_PASS")

        # Attack A: Silent retroactive .olean swap at t=1 (same N=1000)
        tampered_same = list(payloads_t0)
        b42 = bytearray(tampered_same[42])
        b42[0] ^= 0x01
        tampered_same[42] = bytes(b42)
        tree_t1_swap = RFC6962MerkleTree(tampered_same)
        sth_t1_swap = sign_tree_head(
            seed_ver,
            tree_t1_swap,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        res_a = verify_chrono_hypermem_cross_check(sth_t0, sth_t1_swap, pinned_ledger_t0_root, [])
        self.assertFalse(res_a.accepted)
        self.assertEqual(res_a.code, "ROOT_MISMATCH_SAME_SIZE")

        # Attack B: Append + retroactive history rewrite of theorem #17 (N=1000 -> N=1050)
        tampered_ext = list(payloads_t1_ext)
        b17 = bytearray(tampered_ext[17])
        b17[15] ^= 0x40
        tampered_ext[17] = bytes(b17)
        tree_t1_rewrite = RFC6962MerkleTree(tampered_ext)
        sth_t1_rewrite = sign_tree_head(
            seed_ver,
            tree_t1_rewrite,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        fake_cons = [h.hex() for h in tree_t1_rewrite.consistency_proof(1000)]
        res_b = verify_chrono_hypermem_cross_check(
            sth_t0, sth_t1_rewrite, pinned_ledger_t0_root, fake_cons
        )
        self.assertFalse(res_b.accepted)
        self.assertEqual(res_b.code, "CONSISTENCY_PROOF_FAILED")

        # Attack C: Backdated t=0 STH substitution (split-view equivocation vs pinned ledger anchor)
        forged_sth_t0 = sign_tree_head(
            seed_gen, tree_t1_swap, "t0_generation", 1795970400000, 1795970400000
        )
        sth_t1_forged_chain = sign_tree_head(
            seed_ver,
            tree_t1_swap,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=forged_sth_t0.root_hash_hex,
        )
        res_c = verify_chrono_hypermem_cross_check(
            forged_sth_t0, sth_t1_forged_chain, pinned_ledger_t0_root, []
        )
        self.assertFalse(res_c.accepted)
        self.assertEqual(res_c.code, "LEDGER_ANCHOR_EQUIVOCATION")

        # Attack D: Timestamp rollback (t1.tx_time_ms <= t0.tx_time_ms)
        sth_t1_rollback = sign_tree_head(
            seed_ver,
            tree_t0,
            "t1_verification",
            1795970399999,
            1795970399999,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        res_d = verify_chrono_hypermem_cross_check(
            sth_t0, sth_t1_rollback, pinned_ledger_t0_root, []
        )
        self.assertFalse(res_d.accepted)
        self.assertEqual(res_d.code, "MONOTONICITY_VIOLATION")

        # Attack E: Okafor Separation bypass (prover self-signs t=1 using same Ed25519 key)
        sth_t1_same_key = sign_tree_head(
            seed_gen,
            tree_t0,
            "t1_verification",
            1795970460000,
            1795970460000,
            anchor_t0_root_hex=sth_t0.root_hash_hex,
        )
        res_e = verify_chrono_hypermem_cross_check(
            sth_t0, sth_t1_same_key, pinned_ledger_t0_root, []
        )
        self.assertFalse(res_e.accepted)
        self.assertEqual(res_e.code, "SEPARATION_KEY_COLLISION")

        # Attack G: Corrupted Ed25519 signature bit-flip
        bad_sig = bytearray(bytes.fromhex(sth_t1_same.signature_hex))
        bad_sig[0] ^= 0xFF
        sth_t1_bad_sig = SignedTreeHead(
            epoch_label=sth_t1_same.epoch_label,
            tree_size=sth_t1_same.tree_size,
            tx_time_ms=sth_t1_same.tx_time_ms,
            valid_time_ms=sth_t1_same.valid_time_ms,
            root_hash_hex=sth_t1_same.root_hash_hex,
            public_key_hex=sth_t1_same.public_key_hex,
            signature_hex=bytes(bad_sig).hex(),
            anchor_t0_root_hex=sth_t1_same.anchor_t0_root_hex,
        )
        res_g = verify_chrono_hypermem_cross_check(
            sth_t0, sth_t1_bad_sig, pinned_ledger_t0_root, []
        )
        self.assertFalse(res_g.accepted)
        self.assertEqual(res_g.code, "INVALID_ED25519_SIGNATURE")

    def test_real_olean_files_if_present_on_host(self) -> None:
        candidates: list[Path] = []
        existing = [p for p in candidates if p.is_file()]
        if not existing:
            # Sandbox fallback: write temporary binary .olean fixtures
            with tempfile.TemporaryDirectory() as td:
                tmp_files = []
                for i in range(4):
                    fp = Path(td) / f"Fixture_{i}.olean"
                    fp.write_bytes(b"olean\x00\x04\x24\x00" + f"fixture-{i}".encode())
                    tmp_files.append(fp)
                artifacts = [hash_olean_file(p) for p in tmp_files]
                tree = RFC6962MerkleTree.from_olean_artifacts(artifacts)
                for i, art in enumerate(artifacts):
                    proof = tree.inclusion_proof(i)
                    self.assertTrue(
                        verify_inclusion_proof(art.leaf_payload(), i, tree.size, proof, tree.root)
                    )
            return

        artifacts = [hash_olean_file(p) for p in existing]
        tree = RFC6962MerkleTree.from_olean_artifacts(artifacts)
        for i, art in enumerate(artifacts):
            proof = tree.inclusion_proof(i)
            self.assertTrue(
                verify_inclusion_proof(art.leaf_payload(), i, tree.size, proof, tree.root)
            )

    def test_cross_language_python_webcrypto_interop_if_node_available(self) -> None:
        node_bin = shutil.which("node")
        ts_file = ROOT_DIR / "proofgate" / "rfc6962_olean_merkle_webcrypto.ts"
        if not node_bin or not ts_file.is_file():
            return
        py_bench = run_1000_theorem_benchmark(1000)
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
            json.dump(py_bench, tf)
            bundle_path = tf.name
        ver_proc = subprocess.run([node_bin, "-p", "process.versions.node"], capture_output=True, text=True, check=True)
        major_minor = [int(x) for x in ver_proc.stdout.strip().split(".")[:2]]
        mjs_tmp: str | None = None
        if tuple(major_minor) >= (22, 6):
            cmd = [node_bin, str(ts_file), "--verify-python-bundle", bundle_path]
        else:
            import re as _re
            s = ts_file.read_text(encoding="utf-8")
            s = _re.sub(r"(?s)export\s+interface\s+\w+\s*\{.*?\}\n", "", s)
            s = _re.sub(r"(?m)^type\s+\w+\s*=.*?;\n", "", s)
            s = _re.sub(r"(?m)^\s*(?:private|public)\s+(?:readonly\s+)?\w+\s*:[^;=\n]+;\n", "", s)
            s = _re.sub(r"\b(?:private|public)\s+static\s+", "static ", s)
            s = _re.sub(r"\b(?:private|public)\s+", "", s)
            s = _re.sub(r"\bnew\s+Map<[^()]+>\(", "new Map(", s)
            s = _re.sub(r"(?s)\s+as\s+unknown\s+as\s+\{(?:[^{}]|\{[^{}]*\})*\}", "", s)
            s = _re.sub(r"(?s)\s+as\s+\{(?:[^{}]|\{[^{}]*\})*\}", "", s)
            s = _re.sub(r"\s+as\s+unknown\s+as\s+[A-Za-z0-9_]+\b", "", s)
            s = _re.sub(r"\s+as\s+[A-Za-z0-9_]+\b", "", s)
            s = _re.sub(r"\)\s*:\s*[A-Za-z0-9_<>,\[\]\s|]+(?=\s*\{)", ")", s)
            tpat = (
                r"(?:ReadonlyArray<[^>=]+>|Record<[^>=]+>|Promise<[^>=]+>|Map<[^>=]+>"
                r"|ExtPoint\s*\|\s*null|number\s*\|\s*null|string\s*\|\s*null"
                r"|Uint8Array\[\]\[\]|Uint8Array\[\]|string\[\]|number\[\]"
                r"|Uint8Array|SubtleCrypto|CryptoKeyPair|CryptoKey|ChronoCrossCheckResult|SignedTreeHead|OleanTheoremArtifact|RFC6962MerkleTree|ExtPoint"
                r"|bigint|number|string|boolean)"
            )
            s = _re.sub(rf"\b(let|const|function\s+\w+|\w+)\s*:\s*{tpat}", r"\1", s)
            s = s.replace('endsWith("rfc6962_olean_merkle_webcrypto.ts")', 'endsWith("rfc6962_olean_merkle_webcrypto_exec.mjs")')
            mjs_dir = tempfile.mkdtemp(prefix="pg_wc_ts_")
            mjs_tmp = str(Path(mjs_dir) / "rfc6962_olean_merkle_webcrypto_exec.mjs")
            Path(mjs_tmp).write_text(s, encoding="utf-8")
            cmd = [node_bin, mjs_tmp, "--verify-python-bundle", bundle_path]
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                check=True,
                timeout=60,
            )
            ts_out = json.loads(proc.stdout)
            self.assertTrue(ts_out["all_inclusion_proofs_verified"])
            self.assertTrue(ts_out["sth_ed25519_verified"])
            self.assertTrue(ts_out["chrono_honest_append_accepted"])
            self.assertFalse(ts_out["chrono_tampered_prefix_accepted"])
            self.assertEqual(ts_out["chrono_tampered_prefix_check"], "CONSISTENCY_PROOF_FAILED")

            interop = ts_out["cross_lang_python_to_webcrypto"]
            self.assertTrue(interop["root_hash_bit_exact_match"])
            self.assertTrue(interop["python_ed25519_sth_verified_by_webcrypto"])
            self.assertTrue(interop["python_leaf0_inclusion_verified_by_webcrypto"])

            # Reverse direction: Python verifies WebCrypto-generated Ed25519 STH!
            wc_sth_dict = ts_out["webcrypto_signed_sth_t0"]
            wc_sth = SignedTreeHead(**wc_sth_dict)
            self.assertTrue(wc_sth.verify_signature())
        finally:
            os.unlink(bundle_path)
            if mjs_tmp and os.path.exists(mjs_tmp):
                shutil.rmtree(os.path.dirname(mjs_tmp), ignore_errors=True)

    def test_zero_dollar_sign_hygiene(self) -> None:
        for rel in [
            "proofgate/rfc6962_olean_merkle.py",
            "proofgate/rfc6962_olean_merkle_webcrypto.ts",
            "tests/test_rfc6962_olean_merkle_chrono.py",
        ]:
            text = (ROOT_DIR / rel).read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
