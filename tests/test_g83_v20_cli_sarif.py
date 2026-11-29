from __future__ import annotations
import json
import pathlib
import tempfile
from proofgate.cli import main as proofgate_cli_main
from proofgate.g83_v20_hardened_mixgreedy_splice_gate import audit_g83_d1_to_d6_closures, proofgate_g83_v20_6ring_gate_bps

def test_g83_v20_cli_selftest_and_adversarial_and_sarif() -> None:
    closures = audit_g83_d1_to_d6_closures()
    assert all(closures.values()), closures
    assert proofgate_g83_v20_6ring_gate_bps.__code__.co_names == ()
    with tempfile.TemporaryDirectory() as tmp:
        sarif_ok = pathlib.Path(tmp) / "ok.sarif.json"
        rc0 = proofgate_cli_main(["check-g83-mixgreedy-splice", "--v2", "--self-test", "--sarif-out", str(sarif_ok)])
        assert rc0 == 0
        raw_ok = sarif_ok.read_text(encoding="utf-8")
        assert raw_ok.encode("utf-8").count(36) == 0
        doc_ok = json.loads(raw_ok)
        assert doc_ok["runs"][0]["properties"]["verdict"] == "ACCEPT"
        assert doc_ok["runs"][0]["properties"]["gate_bps"] == 54793

        sarif_adv = pathlib.Path(tmp) / "adv.sarif.json"
        rc1 = proofgate_cli_main(["check-g83-mixgreedy-splice", "--v2", "--adversarial-demo", "--sarif-out", str(sarif_adv)])
        assert rc1 == 1
        doc_adv = json.loads(sarif_adv.read_text(encoding="utf-8"))
        assert doc_adv["runs"][0]["properties"]["verdict"] == "REJECT"
