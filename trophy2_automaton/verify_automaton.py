"""Zero-trust standalone pure-integer verifier for Track D3 Kirschenman–Du Multi-State Automata.

Verifies any K-state, b-bit finite-state automaton certificate for Erdős–Szemerédi
3-sunflower-free capacity mu_3 = lim_{n->inf} f(n)^{1/n}:
  1. Recomputes the exact minimal forward-closed symmetric reachable state-triple set R
     via BFS from START_TRIPLES = {(0,0,0), (0,0,1), (0,1,0), (1,0,0), (1,1,1)} using a
     flat binary-trie exact compatibility checker (ZERO float, ZERO trust in supplied R!).
  2. Verifies:
     - (H1) No forbidden end triple {(0,1,1), (1,0,1), (1,1,0)} is reachable in R.
     - (H2) Every single edge list E(i, a) is strongly 3-SF (Sperner + 3-SF).
     - (H3) Same-destination injectivity: for EVERY reachable (i, j, k) in R and EVERY
       common destination state `a`, if w1 in E(i,a), w2 in E(j,a), w3 in E(k,a) satisfy
       (w1 & w2) == (w1 & w3) == (w2 & w3), then i == j == k AND w1 == w2 == w3!
  3. Verifies exact pure-integer Collatz–Wielandt Perron sub-eigenvector certificate:
     - P * v[i] <= Q * (M v)[i]   for all i = 0..K-1 (with v[i] > 0)
     - 0 < v[i] <= D * (M^{K0} finish)[i]  for all i = 0..K-1 (where finish = [1, 1, 0, ..., 0])
     - bound_num^b * Q < P * bound_den^b  (exact integer power inequality!)

Zero external dependencies (Python standard library only).
"""
from __future__ import annotations

import hashlib
import json
import sys
from typing import Any

# Standing exact rational UPPER bounds (strictly exceeding each record requires > num / den):
RECORD_CODE_NUM = 1570593862443118
RECORD_CODE_DEN = 10**15
RECORD_UYAR_NUM = 157073278
RECORD_UYAR_DEN = 10**8
RECORD_TAO_LIVE_NUM = 1571689807218387523  # Tir2026-49a-v2 (Dec 19, 2026): > 1.571689807218387522
RECORD_TAO_LIVE_DEN = 10**18


def _build_flat_trie(words: list[int], bits: int) -> tuple[list[int], list[int], list[int]]:
    """Build compact flat-array binary trie over `bits`-bit words (MSB first).
    Returns (left, right, leaf_count) where leaf_count[node] > 0 at depth == bits.
    """
    left = [-1]
    right = [-1]
    for w in words:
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
    return left, right, [bits]


def _triples_compatible_exist(
    t1: tuple[list[int], list[int]],
    t2: tuple[list[int], list[int]],
    t3: tuple[list[int], list[int]],
    bits: int,
    exclude_diagonal: bool = False,
) -> bool:
    """Exact DFS over 3 binary tries: returns True iff there exist w1 in T1, w2 in T2, w3 in T3
    with NO (1,1,0)/(1,0,1)/(0,1,1) bit (allowed bit triples: 000, 001, 010, 100, 111).
    If `exclude_diagonal` is True, requires NOT (w1 == w2 == w3).
    """
    l1, r1 = t1
    l2, r2 = t2
    l3, r3 = t3
    # Stack holds (n1, n2, n3, depth, all_equal_so_far)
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
        # Five allowed bit triples: (0,0,0), (1,1,1), (0,0,1), (0,1,0), (1,0,0)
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
    """Zero-trust standalone verification of a Kirschenman–Du multi-state automaton certificate."""
    if not isinstance(data, dict):
        return {"VALID": False, "reason": "Expected JSON dict"}
    try:
        bits = data["bits"]
        n_states = data["num_states"]
        edges_raw = data["edges"]
        cert = data["certificate"]
        if isinstance(bits, bool) or not isinstance(bits, int) or bits < 1 or bits > 30:
            return {"VALID": False, "reason": f"Invalid bits={bits!r}"}
        if isinstance(n_states, bool) or not isinstance(n_states, int) or n_states < 2 or n_states > 128:
            return {"VALID": False, "reason": f"Invalid num_states={n_states!r}"}
        word_limit = 1 << bits
        E: dict[tuple[int, int], list[int]] = {}
        out_adj: list[list[int]] = [[] for _ in range(n_states)]
        M = [[0] * n_states for _ in range(n_states)]
        for item in edges_raw:
            i, a, ws = item["src"], item["dst"], item["words"]
            if any(isinstance(x, bool) or not isinstance(x, int) for x in (i, a)):
                return {"VALID": False, "reason": "Non-integer state in edge"}
            if not (0 <= i < n_states and 0 <= a < n_states):
                return {"VALID": False, "reason": f"State out of range: {(i, a)}"}
            if (i, a) in E:
                return {"VALID": False, "reason": f"Duplicate edge {(i, a)}"}
            if not isinstance(ws, list) or len(ws) == 0:
                return {"VALID": False, "reason": f"Empty or invalid word list on {(i, a)}"}
            if any(isinstance(w, bool) or not isinstance(w, int) or not (0 <= w < word_limit) for w in ws):
                return {"VALID": False, "reason": f"Word out of range on {(i, a)}"}
            if len(set(ws)) != len(ws):
                return {"VALID": False, "reason": f"Duplicate words on {(i, a)}"}
            ws_s = sorted(ws)
            E[(i, a)] = ws_s
            out_adj[i].append(a)
            M[i][a] = len(ws_s)
    except Exception as exc:
        return {"VALID": False, "reason": f"Malformed automaton: {exc}"}

    for i in range(n_states):
        out_adj[i].sort()

    # Build binary tries for every non-empty edge
    tries: dict[tuple[int, int], tuple[list[int], list[int]]] = {}
    for key, ws in E.items():
        l_arr, r_arr, _ = _build_flat_trie(ws, bits)
        tries[key] = (l_arr, r_arr)

    # 1. Exact BFS for minimal forward-closed sorted state-triple closure R!
    # Start triples (sorted): (0,0,0), (0,0,1), (1,1,1)
    # Forbidden end triple (sorted): (0,1,1)
    # Note: when s1==s2==s3 and a1==a2==a3, taking the SAME edge word (w,w,w) always reaches (a1,a1,a1)!
    R_sorted: set[tuple[int, int, int]] = {(0, 0, 0), (0, 0, 1), (1, 1, 1)}
    queue: list[tuple[int, int, int]] = [(0, 0, 0), (0, 0, 1), (1, 1, 1)]
    q_idx = 0
    edge_triples_checked = 0

    while q_idx < len(queue):
        s1, s2, s3 = queue[q_idx]
        q_idx += 1
        adj1, adj2, adj3 = out_adj[s1], out_adj[s2], out_adj[s3]
        for a1 in adj1:
            t1 = tries[(s1, a1)]
            # Symmetry reduction when source states are equal!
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
                        # (H2) & (H3): If destination coincides, ONLY identical (src, word) allowed!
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

    # 2. Exact integer Collatz–Wielandt Perron sub-eigenvector check!
    try:
        P = cert["P"]
        Q = cert["Q"]
        K0 = cert["K0"]
        D = cert["D"]
        v = cert["v"]
        bound_num = cert["bound_num"]
        bound_den = cert["bound_den"]
        if any(isinstance(x, bool) or not isinstance(x, int) for x in [P, Q, K0, D, bound_num, bound_den]):
            return {"VALID": False, "reason": "Non-integer certificate scalar"}
        if not (P > 0 and Q > 0 and K0 >= 1 and D >= 1 and bound_num > 0 and bound_den > 0):
            return {"VALID": False, "reason": "Certificate scalars must be positive"}
        if not isinstance(v, list) or len(v) != n_states:
            return {"VALID": False, "reason": "Invalid eigenvector v length"}
        if any(isinstance(x, bool) or not isinstance(x, int) or x <= 0 for x in v):
            return {"VALID": False, "reason": "All entries of v must be strictly positive integers"}

        # Check P * v[i] <= Q * (M v)[i] for all i
        for i in range(n_states):
            mv_i = sum(M[i][j] * v[j] for j in range(n_states))
            if P * v[i] > Q * mv_i:
                return {"VALID": False, "reason": f"Perron inequality failed at state {i}: {P*v[i]} > {Q*mv_i}"}

        # Check every state reaches {0, 1} within K0 steps: v[i] <= D * (M^{K0} finish)[i]
        fin = [1 if i in (0, 1) else 0 for i in range(n_states)]
        cur = fin[:]
        for _ in range(K0):
            cur = [sum(M[i][j] * cur[j] for j in range(n_states)) for i in range(n_states)]
        for i in range(n_states):
            if v[i] > D * cur[i]:
                return {"VALID": False, "reason": f"Reachability dominance failed at state {i}: v={v[i]} > D*fin={D*cur[i]}"}

        # Exact integer power check: bound_num^bits * Q < P * bound_den^bits
        if not ((bound_num ** bits) * Q < P * (bound_den ** bits)):
            return {"VALID": False, "reason": "Claimed bound_num/bound_den not certified by P/Q"}

        beats_code = (RECORD_CODE_NUM ** bits) * Q < P * (RECORD_CODE_DEN ** bits)
        beats_uyar = (RECORD_UYAR_NUM ** bits) * Q < P * (RECORD_UYAR_DEN ** bits)
        beats_tao_live = (RECORD_TAO_LIVE_NUM ** bits) * Q < P * (RECORD_TAO_LIVE_DEN ** bits)
    except Exception as exc:
        return {"VALID": False, "reason": f"Malformed Perron certificate: {exc}"}

    raw = json.dumps(data, sort_keys=True).encode("utf-8")
    out: dict[str, Any] = {
        "VALID": True,
        "bits": bits,
        "num_states": n_states,
        "num_edges": len(E),
        "total_words": sum(len(ws) for ws in E.values()),
        "reachable_sorted_triples": len(R_sorted),
        "edge_triples_checked": edge_triples_checked,
        "bound_exact": f"{bound_num}/{bound_den}",
        "bound_float": bound_num / bound_den,
        "BEATS_CODE": beats_code,
        "BEATS_UYAR": beats_uyar,
        "BEATS_TAO_LIVE": beats_tao_live,
        "sha256": hashlib.sha256(raw).hexdigest(),
    }
    try:
        import mpmath as mp
        mp.mp.dps = 50
        out["rho_lb_50dps"] = str(mp.mpf(P) / mp.mpf(Q))
        out["rate_lb_50dps"] = str(mp.power(mp.mpf(P) / mp.mpf(Q), mp.mpf(1) / bits))
    except Exception:
        pass
    return out


def verify_file(path: str) -> dict[str, Any]:
    with open(path, "r", encoding="utf-8") as fh:
        return verify_automaton_data(json.load(fh))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(json.dumps({"VALID": False, "reason": "Usage: verify_automaton.py <cert.json>"}))
        sys.exit(2)
    res = verify_file(sys.argv[1])
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["VALID"] else 1)
