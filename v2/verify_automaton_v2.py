#!/usr/bin/env python3
"""Zero-trust, zero-float, zero-assert standalone Python 3 stdlib verifier for Constant 49a v2.

Independently verifies any K-state, b-bit Kirschenman-Du finite-state automaton certificate for
the Erdos-Szemeredi 3-sunflower-free capacity C_49a = lim_{n->inf} f(n)^{1/n}:
  1. Recomputes the exact minimal forward-closed symmetric reachable state-triple closure R
     via BFS from START_TRIPLES = {(0,0,0), (0,0,1), (1,1,1)} (ignoring any supplied R).
     Uses MSB-first flat binary tries plus exact (must1, must0) bitmask pruning.
  2. Verifies:
     - (H1) Forbidden end triple (0, 1, 1) is unreachable in R.
     - (H2) Every edge word list E(i, a) is strongly 3-sunflower-free (Sperner + 3-SF).
     - (H3) Same-destination injectivity: for every reachable (i, j, k) in R and every
       common destination a, if w1 in E(i,a), w2 in E(j,a), w3 in E(k,a) satisfy
       (w1 & w2) == (w1 & w3) == (w2 & w3), then i == j == k and w1 == w2 == w3.
  3. Verifies exact pure-integer Collatz-Wielandt Perron sub-eigenvector inequalities:
     - P * v[i] <= Q * (M v)[i]                  for all i = 0..K-1 (with v[i] > 0)
     - v[i] <= D * (M^{K0} finish)[i]            for all i = 0..K-1 (finish = [1, 1, 0, ..., 0])
     - bound_num^b * Q < P * bound_den^b         (exact big-integer power inequality)

Zero external dependencies (Python 3 standard library only). Zero floating-point arithmetic.
Zero assert statements (safe under python -O).
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any

# Standing exact rational lower bounds on teorth/optimizationproblems Constant 49a
RECORD_TIR_V2_NUM = 1571689807218387522
RECORD_TIR_V2_DEN = 10**18
RECORD_KAMIETH_V1_NUM = 1571689854470080128
RECORD_KAMIETH_V1_DEN = 10**18
RECORD_TIR_V3_NUM = 1571689857342118635
RECORD_TIR_V3_DEN = 10**18


def _is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _build_flat_trie(words: list[int], bits: int) -> tuple[list[int], list[int], int, int]:
    """Build compact flat-array binary trie (MSB-first) and exact (must1, must0) bitmasks."""
    left = [-1]
    right = [-1]
    full = (1 << bits) - 1
    m1 = full
    m0 = full
    for w in words:
        m1 &= w
        m0 &= (full ^ w)
        node = 0
        for b in range(bits - 1, -1, -1):
            if (w >> b) & 1:
                nxt = right[node]
                if nxt == -1:
                    nxt = len(left)
                    left.append(-1)
                    right.append(-1)
                    right[node] = nxt
                node = nxt
            else:
                nxt = left[node]
                if nxt == -1:
                    nxt = len(left)
                    left.append(-1)
                    right.append(-1)
                    left[node] = nxt
                node = nxt
    return left, right, m1, m0


def _triples_compatible_exist(
    t1: tuple[list[int], list[int], int, int],
    t2: tuple[list[int], list[int], int, int],
    t3: tuple[list[int], list[int], int, int],
    bits: int,
    exclude_diagonal: bool = False,
) -> bool:
    """Exact DFS over 3 binary tries: returns True iff there exist w1 in T1, w2 in T2, w3 in T3
    with (w1 & w2) == (w1 & w3) == (w2 & w3) (and NOT w1 == w2 == w3 if exclude_diagonal).
    """
    l1, r1, m1a, m0a = t1
    l2, r2, m1b, m0b = t2
    l3, r3, m1c, m0c = t3
    if ((m1a & m1b & m0c) | (m1a & m0b & m1c) | (m0a & m1b & m1c)) != 0:
        return False
    stack: list[tuple[int, int, int, int, bool]] = [(0, 0, 0, 0, True)]
    while stack:
        n1, n2, n3, depth, all_eq = stack.pop()
        if depth == bits:
            if not exclude_diagonal or not all_eq:
                return True
            continue
        nd = depth + 1
        a0, a1 = l1[n1], r1[n1]
        b0, b1 = l2[n2], r2[n2]
        c0, c1 = l3[n3], r3[n3]
        if a0 != -1 and b0 != -1 and c0 != -1:
            stack.append((a0, b0, c0, nd, all_eq))
        if a1 != -1 and b1 != -1 and c1 != -1:
            stack.append((a1, b1, c1, nd, all_eq))
        if a0 != -1 and b0 != -1 and c1 != -1:
            stack.append((a0, b0, c1, nd, False))
        if a0 != -1 and b1 != -1 and c0 != -1:
            stack.append((a0, b1, c0, nd, False))
        if a1 != -1 and b0 != -1 and c0 != -1:
            stack.append((a1, b0, c0, nd, False))
    return False


def verify_automaton_data(data: dict[str, Any]) -> dict[str, Any]:
    """Zero-trust standalone pure-integer verification of a Kirschenman-Du automaton certificate."""
    t0 = time.monotonic()
    if not isinstance(data, dict):
        return {"VALID": False, "reason": "Expected JSON object"}
    try:
        bits = data["bits"]
        n_states = data["num_states"]
        edges_raw = data["edges"]
        cert = data["certificate"]
        if not _is_strict_int(bits) or bits < 1 or bits > 30:
            return {"VALID": False, "reason": f"Invalid bits={bits!r}"}
        if not _is_strict_int(n_states) or n_states < 2 or n_states > 256:
            return {"VALID": False, "reason": f"Invalid num_states={n_states!r}"}
        if not isinstance(edges_raw, list) or len(edges_raw) == 0:
            return {"VALID": False, "reason": "Invalid or empty edges list"}
        word_limit = 1 << bits
        E: dict[tuple[int, int], list[int]] = {}
        out_adj: list[list[int]] = [[] for _ in range(n_states)]
        M = [[0] * n_states for _ in range(n_states)]
        for item in edges_raw:
            if not isinstance(item, dict):
                return {"VALID": False, "reason": "Malformed edge item"}
            i, a, ws = item["src"], item["dst"], item["words"]
            if not _is_strict_int(i) or not _is_strict_int(a):
                return {"VALID": False, "reason": "Non-integer state in edge"}
            if not (0 <= i < n_states and 0 <= a < n_states):
                return {"VALID": False, "reason": f"State out of range: {(i, a)}"}
            if (i, a) in E:
                return {"VALID": False, "reason": f"Duplicate edge {(i, a)}"}
            if not isinstance(ws, list) or len(ws) == 0:
                return {"VALID": False, "reason": f"Empty or invalid word list on {(i, a)}"}
            seen: set[int] = set()
            for w in ws:
                if not _is_strict_int(w) or not (0 <= w < word_limit):
                    return {"VALID": False, "reason": f"Word out of range on {(i, a)}: {w!r}"}
                if w in seen:
                    return {"VALID": False, "reason": f"Duplicate word {w} on {(i, a)}"}
                seen.add(w)
            ws_s = sorted(ws)
            E[(i, a)] = ws_s
            out_adj[i].append(a)
            M[i][a] = len(ws_s)
    except Exception as exc:
        return {"VALID": False, "reason": f"Malformed automaton: {exc}"}

    for i in range(n_states):
        out_adj[i].sort()

    tries = {key: _build_flat_trie(ws, bits) for key, ws in E.items()}

    # 1. Exact BFS for minimal forward-closed sorted state-triple closure R
    R_sorted: set[tuple[int, int, int]] = {(0, 0, 0), (0, 0, 1), (1, 1, 1)}
    queue: list[tuple[int, int, int]] = [(0, 0, 0), (0, 0, 1), (1, 1, 1)]
    q_idx = 0
    edge_triples_checked = 0
    ordered_triples_count = 0

    while q_idx < len(queue):
        s1, s2, s3 = queue[q_idx]
        q_idx += 1
        adj1, adj2, adj3 = out_adj[s1], out_adj[s2], out_adj[s3]
        for a1 in adj1:
            t1 = tries[(s1, a1)]
            for a2 in adj2:
                if s1 == s2 and a2 < a1:
                    continue
                t2 = tries[(s2, a2)]
                for a3 in adj3:
                    if s2 == s3 and a3 < a2:
                        continue
                    t3 = tries[(s3, a3)]
                    edge_triples_checked += 1
                    same_dst = (a1 == a2 == a3)
                    same_src = (s1 == s2 == s3)
                    if same_dst:
                        if _triples_compatible_exist(t1, t2, t3, bits, exclude_diagonal=same_src):
                            return {
                                "VALID": False,
                                "reason": f"Same-destination violation: ({s1},{s2},{s3}) -> ({a1},{a2},{a3})",
                            }
                        if same_src:
                            diag_dst = (a1, a1, a1)
                            if diag_dst not in R_sorted:
                                R_sorted.add(diag_dst)
                                queue.append(diag_dst)
                    else:
                        dst = tuple(sorted((a1, a2, a3)))
                        if dst == (0, 1, 1):
                            if _triples_compatible_exist(t1, t2, t3, bits, exclude_diagonal=False):
                                return {
                                    "VALID": False,
                                    "reason": f"Forbidden end triple (0,1,1) reached from ({s1},{s2},{s3}) via ({a1},{a2},{a3})",
                                }
                        elif dst not in R_sorted:
                            if _triples_compatible_exist(t1, t2, t3, bits, exclude_diagonal=False):
                                R_sorted.add(dst)
                                queue.append(dst)

    for s1, s2, s3 in R_sorted:
        distinct = len({s1, s2, s3})
        ordered_triples_count += 1 if distinct == 1 else (3 if distinct == 2 else 6)

    # 2. Exact big-integer Collatz-Wielandt Perron sub-eigenvector check
    try:
        P = cert["P"]
        Q = cert["Q"]
        K0 = cert["K0"]
        D = cert["D"]
        v = cert["v"]
        bound_num = cert["bound_num"]
        bound_den = cert["bound_den"]
        if any(not _is_strict_int(x) for x in (P, Q, K0, D, bound_num, bound_den)):
            return {"VALID": False, "reason": "Non-integer certificate scalar"}
        if not (P > 0 and Q > 0 and K0 >= 1 and D >= 1 and bound_num > 0 and bound_den > 0):
            return {"VALID": False, "reason": "Certificate scalars must be positive"}
        if not isinstance(v, list) or len(v) != n_states:
            return {"VALID": False, "reason": "Invalid eigenvector v length"}
        if any((not _is_strict_int(x)) or x <= 0 for x in v):
            return {"VALID": False, "reason": "All entries of v must be strictly positive integers"}

        for i in range(n_states):
            mv_i = sum(M[i][j] * v[j] for j in range(n_states))
            if P * v[i] > Q * mv_i:
                return {"VALID": False, "reason": f"Perron inequality failed at state {i}: {P*v[i]} > {Q*mv_i}"}

        cur = [1 if i in (0, 1) else 0 for i in range(n_states)]
        for _ in range(K0):
            cur = [sum(M[i][j] * cur[j] for j in range(n_states)) for i in range(n_states)]
        min_reach = min(cur)
        for i in range(n_states):
            if v[i] > D * cur[i]:
                return {"VALID": False, "reason": f"Reachability dominance failed at state {i}: v={v[i]} > D*fin={D*cur[i]}"}

        if not ((bound_num ** bits) * Q < P * (bound_den ** bits)):
            return {"VALID": False, "reason": "Claimed bound_num/bound_den not certified by P/Q"}

        beats_tir_v2 = (RECORD_TIR_V2_NUM ** bits) * Q < P * (RECORD_TIR_V2_DEN ** bits)
        beats_kamieth_v1 = (RECORD_KAMIETH_V1_NUM ** bits) * Q < P * (RECORD_KAMIETH_V1_DEN ** bits)
        beats_tir_v3 = (RECORD_TIR_V3_NUM ** bits) * Q < P * (RECORD_TIR_V3_DEN ** bits)
    except Exception as exc:
        return {"VALID": False, "reason": f"Malformed Perron certificate: {exc}"}

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    raw = json.dumps(data, sort_keys=True).encode("utf-8")
    return {
        "VALID": True,
        "bits": bits,
        "num_states": n_states,
        "num_edges": len(E),
        "total_words": sum(len(ws) for ws in E.values()),
        "reachable_sorted_triples": len(R_sorted),
        "reachable_ordered_triples": ordered_triples_count,
        "edge_triples_checked": edge_triples_checked,
        "K0": K0,
        "min_M_K0_finish": min_reach,
        "P": str(P),
        "Q": str(Q),
        "D": str(D),
        "bound_exact": f"{bound_num}/{bound_den}",
        "BEATS_TIR_V2": beats_tir_v2,
        "BEATS_KAMIETH_V1": beats_kamieth_v1,
        "BEATS_TIR_V3": beats_tir_v3,
        "canonical_sha256": hashlib.sha256(raw).hexdigest(),
        "elapsed_ms": elapsed_ms,
    }


def verify_file(path: str | Path) -> dict[str, Any]:
    p = Path(path)
    raw_bytes = p.read_bytes()
    res = verify_automaton_data(json.loads(raw_bytes.decode("utf-8")))
    res["file_sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    return res


def run_negative_controls() -> tuple[int, int]:
    """Run 8/8 planted-error negative controls (zero asserts, returns (rejected, total))."""
    base = {
        "bits": 4,
        "num_states": 2,
        "edges": [
            {"src": 0, "dst": 0, "words": [7]},
            {"src": 0, "dst": 1, "words": [14]},
            {"src": 1, "dst": 0, "words": [11]},
            {"src": 1, "dst": 1, "words": [13]},
        ],
        "certificate": {
            "P": 2, "Q": 1, "K0": 1, "D": 1, "v": [1, 1],
            "bound_num": 118, "bound_den": 100,
        },
    }
    if not verify_automaton_data(base)["VALID"]:
        return 0, 8

    def clone():
        return json.loads(json.dumps(base))

    cases = []
    c1 = clone(); c1["edges"][0]["words"] = [1, 2, 4]; cases.append(("3-sunflower on single edge", c1))
    c2 = clone(); c2["edges"][0]["words"] = [3, 7]; cases.append(("Sperner subset violation", c2))
    c3 = clone(); c3["edges"][0]["words"] = [14]; c3["edges"][3]["words"] = [14]; cases.append(("Forbidden (0,1,1) reached", c3))
    c4 = clone(); c4["edges"][2]["words"] = [7]; cases.append(("Same-destination injectivity violation", c4))
    c5 = clone(); c5["edges"][0]["words"] = [7, 7]; cases.append(("Duplicate word on edge", c5))
    c6 = clone(); c6["certificate"]["P"] = 3; cases.append(("Inflated Perron P", c6))
    c7 = clone(); c7["certificate"]["v"] = [1, 0]; cases.append(("Non-positive sub-eigenvector entry", c7))
    c8 = clone(); c8["certificate"]["bound_num"] = 120; cases.append(("Uncertified bound_num", c8))

    rejected = 0
    for name, payload in cases:
        r = verify_automaton_data(payload)
        if not r["VALID"]:
            rejected += 1
        else:
            print(f"NEGATIVE CONTROL FAILED TO REJECT: {name}", file=sys.stderr)
    return rejected, len(cases)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(json.dumps({"VALID": False, "reason": "Usage: verify_automaton_v2.py <cert.json> [--controls]"}))
        sys.exit(2)
    res = verify_file(sys.argv[1])
    if "--controls" in sys.argv[2:]:
        rej, tot = run_negative_controls()
        res["negative_controls_rejected"] = f"{rej}/{tot}"
        if rej != tot:
            res["VALID"] = False
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["VALID"] else 1)
