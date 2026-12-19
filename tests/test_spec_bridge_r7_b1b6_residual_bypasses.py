# SPDX-License-Identifier: MIT
import ast
import pathlib
import unittest

from proofgate.spec_bridge_audit_gate import (
    SPEC_BRIDGE_VIOLATION_CODE,
    audit_spec_bridge,
)


class TestSpecBridgeR7B1B6ResidualBypasses(unittest.TestCase):
    def test_r7a_named_instance_sorry_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "class SidonBridge (n : Nat) : Prop where\n"
            "  sound : hasSidonAux n 5 = false -> RealSpec n\n"
            "instance badBridgeInst (n : Nat) : SidonBridge n := \u27e8by sorry\u27e9\n"
            "theorem main_spec : RealSpec 10 := SidonBridge.sound no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)
        self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, res["violations"])

    def test_r7b_opaque_extern_bridge_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            '@[extern "fake_c_bridge"] opaque cBridge : hasSidonAux 10 5 = false -> RealSpec 10\n'
            "theorem main_spec : RealSpec 10 := cBridge no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)

    def test_r7c_lambda_wildcard_discard_decoy_sink_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "theorem decoy_sink (n : Nat) : n + 0 = n :=\n"
            "  (fun _ => Nat.add_zero n) no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)

    def test_r7d_function_const_discard_decoy_sink_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "theorem decoy_sink (n : Nat) : n + 0 = n :=\n"
            "  Function.const _ (Nat.add_zero n) no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)

    def test_r7e_simp_bool_reduction_orphan_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by simp [hasSidonAux]\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)

    def test_r7f_anonymous_instance_where_sorry_rejected(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "class SidonBridge (n : Nat) : Prop where\n"
            "  sound : hasSidonAux n 5 = false -> RealSpec n\n"
            "instance : SidonBridge 10 where\n"
            "  sound _ := by sorry\n"
            "theorem main_spec : RealSpec 10 := SidonBridge.sound no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["exit_code"], 2)

    def test_legitimate_sound_instance_bridge_accepted(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "class SidonBridge (n : Nat) : Prop where\n"
            "  sound : hasSidonAux n 5 = false -> RealSpec n\n"
            "instance goodBridgeInst (n : Nat) : SidonBridge n := \u27e8fun h => realProof n h\u27e9\n"
            "theorem main_spec : RealSpec 10 := SidonBridge.sound no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["exit_code"], 0)

    def test_legitimate_simp_bridge_to_declarative_sink_accepted(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by simp [hasSidonAux]\n"
            "theorem aux_sound : hasSidonAux 10 5 = false -> RealSpec 10 := fun h => realProof h\n"
            "theorem main_spec : RealSpec 10 := aux_sound no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["exit_code"], 0)

    def test_legitimate_non_wildcard_lambda_bridge_accepted(self) -> None:
        src = (
            "def hasSidonAux (n k : Nat) : Bool := false\n"
            "theorem no_sidon_10_5 : hasSidonAux 10 5 = false := by decide\n"
            "theorem main_spec : RealSpec 10 := (fun h => realProof h) no_sidon_10_5\n"
        )
        res = audit_spec_bridge(src)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["exit_code"], 0)

    def test_static_kural3_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


if __name__ == "__main__":
    unittest.main()
