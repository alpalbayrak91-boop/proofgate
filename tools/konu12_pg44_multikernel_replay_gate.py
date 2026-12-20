# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""ProofGate G1 Deterministic 4-Kernel Heterogeneous Lean 4.36.0 Replay Verifier.

Closes 3 live-discovered traps from DR-KONU-PG-44-202612060220:
  - Trap-1: leanchecker / leanchecker-paranoid --from-export return rc=0 on sorryAx & custom axioms.
  - Trap-2: ALL 5 NDJSON checkers return rc=0 on an empty 0-byte NDJSON file.
  - Trap-3: Bundled v4.36.0 lean4lean fails with 'incompatible header' on v4.36.0 .olean files.

Enforces a 4-kernel, 3-runtime (C++, Rust, Lean) heterogeneous NDJSON quorum:
  1. leanchecker-paranoid (C++ hardened allocator)
  2. nanoda_bin 0.4.17 (Rust, explicit permitted_axioms)
  3. con-leche --verified (Lean, formally proven consistent against set-theoretic model)
  4. con-ron --verified (Rust port of con-leche, Aeneas-verified refinement)
"""

import json
import os
import re
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

DEFAULT_TOOLCHAIN = os.environ.get("PROOFGATE_PG44_TOOLCHAIN") or str(Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0")
STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

KERNEL_RUNTIMES = {
    "leanchecker_paranoid": "cpp_hardened",
    "nanoda_bin": "rust_independent",
    "con_leche": "lean_verified",
    "con_ron": "rust_aeneas_verified",
}


def inspect_ndjson_stream(ndjson_path: Path, required_decls: Sequence[str]) -> Dict[str, object]:
    """Fail-closed static NDJSON preflight (Trap-1 & Trap-2 guard)."""
    if not ndjson_path.exists():
        return {"ok": False, "reason": "NDJSON_MISSING", "bytes": 0, "axioms": [], "found_decls": []}
    raw = ndjson_path.read_text(encoding="utf-8")
    nbytes = len(raw.encode("utf-8"))
    if nbytes == 0:
        return {"ok": False, "reason": "EMPTY_NDJSON_TRAP2", "bytes": 0, "axioms": [], "found_decls": []}

    names: Dict[int, str] = {}
    axioms: List[str] = []
    decls_seen = set()

    def _resolve_name(nid: int) -> str:
        return names.get(nid, str(nid))

    for idx, line in enumerate(raw.splitlines()):
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            return {"ok": False, "reason": f"INVALID_JSON_LINE_{idx}:{exc}", "bytes": nbytes, "axioms": axioms, "found_decls": []}
        if "in" in obj:
            in_id = obj["in"]
            if "str" in obj:
                pre = _resolve_name(obj["str"]["pre"]) if obj["str"]["pre"] != 0 else ""
                s = obj["str"]["str"]
                names[in_id] = f"{pre}.{s}" if pre else s
            elif "num" in obj:
                pre = _resolve_name(obj["num"]["pre"]) if obj["num"]["pre"] != 0 else ""
                names[in_id] = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
        if "axiom" in obj:
            aname = _resolve_name(obj["axiom"]["name"])
            axioms.append(aname)
            decls_seen.add(aname)
        for key in ("thm", "def", "opaque", "quot", "inductive"):
            if key in obj and isinstance(obj[key], dict) and "name" in obj[key]:
                decls_seen.add(_resolve_name(obj[key]["name"]))

    disallowed = sorted(set(axioms) - STANDARD_AXIOMS)
    missing = [d for d in required_decls if d not in decls_seen]
    if disallowed:
        return {
            "ok": False,
            "reason": f"DISALLOWED_AXIOMS:{','.join(disallowed)}",
            "bytes": nbytes,
            "axioms": sorted(set(axioms)),
            "found_decls": sorted(d for d in required_decls if d in decls_seen),
        }
    if missing:
        return {
            "ok": False,
            "reason": f"MISSING_TARGET_DECLS:{','.join(missing)}",
            "bytes": nbytes,
            "axioms": sorted(set(axioms)),
            "found_decls": sorted(d for d in required_decls if d in decls_seen),
        }
    return {
        "ok": True,
        "reason": "OK",
        "bytes": nbytes,
        "axioms": sorted(set(axioms)),
        "found_decls": sorted(required_decls),
    }


def verify_ndjson_multikernel(
    ndjson_path: Path,
    required_decls: Sequence[str],
    toolchain: str = DEFAULT_TOOLCHAIN,
    timeout_s: int = 15,
) -> Dict[str, object]:
    """Run Trap-1/2 NDJSON preflight + 4-kernel 3-runtime heterogeneous quorum."""
    pre = inspect_ndjson_stream(ndjson_path, required_decls)
    if not pre["ok"]:
        return {"verdict": "REJECT", "stage": "PREFLIGHT", "preflight": pre, "kernels": {}}

    bin_dir = Path(toolchain) / "bin"
    env = dict(os.environ)
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
    with tempfile.NamedTemporaryFile("w", suffix="_nanoda.json", delete=False) as tf:
        json.dump(
            {
                "export_file_path": str(ndjson_path),
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "nat_extension": True,
                "string_extension": True,
                "num_threads": 2,
            },
            tf,
        )
        nanoda_cfg = Path(tf.name)

    cmds: List[Tuple[str, List[str]]] = [
        ("leanchecker_paranoid", [str(bin_dir / "leanchecker-paranoid"), "--from-export", str(ndjson_path)]),
        ("nanoda_bin", [str(bin_dir / "nanoda_bin"), str(nanoda_cfg)]),
        ("con_leche", [str(bin_dir / "con-leche"), "--verified", str(ndjson_path)]),
        ("con_ron", [str(bin_dir / "con-ron"), "--verified", str(ndjson_path)]),
    ]
    kernels: Dict[str, Dict[str, object]] = {}
    passed_runtimes = set()
    try:
        for kname, cmd in cmds:
            t0 = time.perf_counter()
            proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout_s)
            ms = round((time.perf_counter() - t0) * 1000.0, 1)
            combined = (proc.stdout.strip() + " | " + proc.stderr.strip()).strip(" |")
            decl_match = re.search(r"accepted\s+(\d+)\s+declarations", combined)
            accepted_decls = int(decl_match.group(1)) if decl_match else None
            ok = proc.returncode == 0 and (accepted_decls is None or accepted_decls > 0)
            if ok:
                passed_runtimes.add(KERNEL_RUNTIMES[kname])
            kernels[kname] = {
                "rc": proc.returncode,
                "ms": ms,
                "runtime": KERNEL_RUNTIMES[kname],
                "accepted_decls": accepted_decls,
                "ok": ok,
                "out": combined[:180],
            }
    finally:
        nanoda_cfg.unlink(missing_ok=True)

    all_ok = all(v["ok"] for v in kernels.values()) and len(passed_runtimes) >= 3
    return {
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "stage": "QUORUM",
        "distinct_runtimes_passed": len(passed_runtimes),
        "preflight": pre,
        "kernels": kernels,
    }


def _four_kernels_and_exporter_ready(toolchain: str = DEFAULT_TOOLCHAIN) -> bool:
    b = Path(toolchain) / "bin"
    return all((b / k).is_file() for k in ("lean", "leanexport", "leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"))


class TestPG44MultiKernelGate(unittest.TestCase):
    @unittest.skipUnless(_four_kernels_and_exporter_ready(), "4-kernel Lean 4.36.0 binaries not installed on runner")
    def test_clean_accepted_and_three_traps_rejected(self) -> None:
        tc_root = Path(DEFAULT_TOOLCHAIN)
        tc_bin = tc_root / "bin"
        lean_lib = tc_root / "lib" / "lean"
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            specs = [
                ("Clean", "theorem pg44_clean (n : Nat) : n + 0 = n := Nat.add_zero n\n", "pg44_clean"),
                ("PoisonSorry", "theorem pg44_bad : False := sorry\n", "pg44_bad"),
                ("PoisonAxiom", "axiom pg44_fake : False\ntheorem pg44_bad2 : False := pg44_fake\n", "pg44_bad2"),
            ]
            env = dict(os.environ, LEAN_PATH=f"{work}:{lean_lib}", PATH=f"{tc_bin}:{os.environ.get('PATH', '')}")
            for mod, src_code, decl in specs:
                (work / f"{mod}.lean").write_text(src_code, encoding="utf-8")
                subprocess.run([str(tc_bin / "lean"), "-o", f"{mod}.olean", f"{mod}.lean"], cwd=str(work), capture_output=True, check=True)
                exp = subprocess.run([str(tc_bin / "leanexport"), mod, "--", decl], cwd=str(work), env=env, capture_output=True, text=True, check=True)
                (work / f"{mod}.ndjson").write_text(exp.stdout, encoding="utf-8")

            res_clean = verify_ndjson_multikernel(work / "Clean.ndjson", ["pg44_clean"])
            self.assertEqual(res_clean["verdict"], "ACCEPT")
            self.assertEqual(res_clean["distinct_runtimes_passed"], 4)

            empty_nd = work / "Empty0B.ndjson"
            empty_nd.write_text("", encoding="utf-8")
            res_empty = verify_ndjson_multikernel(empty_nd, ["pg44_clean"])
            self.assertEqual(res_empty["verdict"], "REJECT")
            self.assertEqual(res_empty["preflight"]["reason"], "EMPTY_NDJSON_TRAP2")

            res_sorry = verify_ndjson_multikernel(work / "PoisonSorry.ndjson", ["pg44_bad"])
            self.assertEqual(res_sorry["verdict"], "REJECT")
            self.assertIn("sorryAx", res_sorry["preflight"]["reason"])

            res_ax = verify_ndjson_multikernel(work / "PoisonAxiom.ndjson", ["pg44_bad2"])
            self.assertEqual(res_ax["verdict"], "REJECT")
            self.assertIn("pg44_fake", res_ax["preflight"]["reason"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
