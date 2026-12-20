"""Self-contained zero-trust & adversarial verification test suite for both Constant 49a trophies.

Run directly with Python standard library (zero external dependencies):
    python tests/test_verify_all.py
or via pytest:
    pytest tests/test_verify_all.py
"""
from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "trophy1_erasure"))
sys.path.insert(0, str(ROOT / "trophy2_automaton"))

from verify_automaton import verify_automaton_data, verify_file as verify_auto_file  # noqa: E402
from verify_erasure_cert import verify_erasure_certificate, verify_file as verify_erasure_file  # noqa: E402

ERASURE_CERT_PATH = ROOT / "trophy1_erasure" / "best_erasure_cert.json"
AUTOMATON_CERT_PATH = ROOT / "trophy2_automaton" / "best_automaton_cert.json"


def test_trophy1_clean_room_erasure_certificate() -> None:
    res = verify_erasure_file(str(ERASURE_CERT_PATH))
    assert res["VALID"] is True, f"Trophy #1 failed: {res}"
    assert res["Q_exact"] == "157075037/100000000"
    assert res["BEATS_CODE"] is True
    assert res["BEATS_KAWANE"] is True
    assert res["BEATS_UYAR"] is True


def test_trophy1_rejects_8_adversarial_controls() -> None:
    base = json.loads(ERASURE_CERT_PATH.read_text(encoding="utf-8"))

    t1 = copy.deepcopy(base); t1["inner"]["hub_masks"] = [1, 2, 4]
    assert verify_erasure_certificate(t1)["VALID"] is False

    t2 = copy.deepcopy(base); t2["inner"]["leaf_masks"].append((1 << 11) - 1)
    assert verify_erasure_certificate(t2)["VALID"] is False

    t3 = copy.deepcopy(base); t3["inner"]["leaf_masks"] = [0b00000111110, 0b11111000000]
    assert verify_erasure_certificate(t3)["VALID"] is False

    t4 = copy.deepcopy(base); t4["outer"]["masks"] = [1, 2, 4]
    assert verify_erasure_certificate(t4)["VALID"] is False

    t5 = copy.deepcopy(base); t5["params"]["L"][0] += 10**9
    assert verify_erasure_certificate(t5)["VALID"] is False

    t6 = copy.deepcopy(base); t6["params"]["B"][0] += 10**9
    assert verify_erasure_certificate(t6)["VALID"] is False

    t7 = copy.deepcopy(base); t7["params"]["Q"][0] += 10**5
    assert verify_erasure_certificate(t7)["VALID"] is False

    t8 = copy.deepcopy(base); t8["params"]["R"][0] += 10**9
    assert verify_erasure_certificate(t8)["VALID"] is False


def _toy_valid_automaton() -> dict:
    return {
        "bits": 4,
        "num_states": 2,
        "edges": [
            {"src": 0, "dst": 0, "words": [7]},
            {"src": 0, "dst": 1, "words": [14]},
            {"src": 1, "dst": 0, "words": [11]},
            {"src": 1, "dst": 1, "words": [13]},
        ],
        "certificate": {
            "P": 2,
            "Q": 1,
            "K0": 1,
            "D": 1,
            "v": [1, 1],
            "bound_num": 118,
            "bound_den": 100,
        },
    }


def test_trophy2_rejects_8_adversarial_controls() -> None:
    base = _toy_valid_automaton()
    assert verify_automaton_data(base)["VALID"] is True

    t1 = copy.deepcopy(base); t1["edges"][0]["words"] = [1, 2, 4]
    assert verify_automaton_data(t1)["VALID"] is False

    t2 = copy.deepcopy(base); t2["edges"][0]["words"] = [3, 7]
    assert verify_automaton_data(t2)["VALID"] is False

    t3 = copy.deepcopy(base); t3["edges"][0]["words"] = [14]; t3["edges"][3]["words"] = [14]
    assert verify_automaton_data(t3)["VALID"] is False

    t4 = copy.deepcopy(base); t4["edges"][2]["words"] = [7]
    assert verify_automaton_data(t4)["VALID"] is False

    t5 = copy.deepcopy(base); t5["edges"][0]["words"] = [7, 7]
    assert verify_automaton_data(t5)["VALID"] is False

    t6 = copy.deepcopy(base); t6["certificate"]["P"] = 3
    assert verify_automaton_data(t6)["VALID"] is False

    t7 = copy.deepcopy(base); t7["certificate"]["v"] = [1, 0]
    assert verify_automaton_data(t7)["VALID"] is False

    t8 = copy.deepcopy(base); t8["certificate"]["bound_num"] = 120
    assert verify_automaton_data(t8)["VALID"] is False


def test_trophy2_world_record_automaton_certificate() -> None:
    res = verify_auto_file(str(AUTOMATON_CERT_PATH))
    assert res["VALID"] is True, f"Trophy #2 failed: {res}"
    assert res["num_states"] == 26
    assert res["num_edges"] == 218
    assert res["total_words"] == 8605
    assert res["bound_exact"] == "1571689854470080128/1000000000000000000"
    assert res["BEATS_CODE"] is True
    assert res["BEATS_UYAR"] is True
    assert res["BEATS_TAO_LIVE"] is True


if __name__ == "__main__":
    for fn in (
        test_trophy1_clean_room_erasure_certificate,
        test_trophy1_rejects_8_adversarial_controls,
        test_trophy2_rejects_8_adversarial_controls,
        test_trophy2_world_record_automaton_certificate,
    ):
        fn()
        print(f"PASS: {fn.__name__}")
    print("\nALL 4 VERIFICATION SUITES PASSED (BOTH TROPHIES VALID + 16/16 ADVERSARIAL CONTROLS REJECTED).")
