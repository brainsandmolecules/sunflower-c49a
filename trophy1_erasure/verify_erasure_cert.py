"""Zero-trust standalone exact-rational verifier for Track D3 Blow-Up Weighted Erasure certificates.

Certifies rigorous asymptotic lower bounds on the Erdős–Szemerédi 3-sunflower-free capacity
mu_3 = lim_{n->inf} f(n)^{1/n} via the Blow-Up Weighted Erasure Double-Chain Theorem:
  - Inner chain: r_in-pendant DEGKM caterpillar (Hub + r_in identical Leaves) whose
    (n_leaf - 1)-bit leaf traces are 100% pairwise intersecting and non-empty.
  - Outer chain: Sperner 3-SF DEGKM chain weighted by rational t in (0, 1] on interior zeros,
    blown up M-fold so each hole selects 1 of M intersecting leaf slots to leave empty.
  - Separate-core encoding: non-intersecting core interior bits live on a disjoint ground-set
    component indexed by the constant number of active tiles.

Zero floating-point proof claims: ALL checks use exact Python integer and fractions.Fraction
arithmetic. Zero external dependencies (Python standard library only).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import sys
from typing import Any

# Exact rational strict upper bounds on standing benchmarks:
RECORD_CODE = Fraction(1570593862443118, 10**15)     # code.md / GuptaC492026 (> 1.570593862443117)
RECORD_KAWANE = Fraction(1570659483828805, 10**15)   # KawaneC492026b (> 1.570659483828804)
RECORD_UYAR = Fraction(157073277, 10**8)             # UyaC492026 (> 1.57073277)
RECORD_TAO_LIVE = Fraction(1571689807218387523, 10**18)  # Tir2026-49a-v2 (> 1.571689807218387522)


def _parse_frac(obj: Any, name: str) -> Fraction:
    if isinstance(obj, list) and len(obj) == 2:
        num, den = obj
        if isinstance(num, int) and not isinstance(num, bool) and isinstance(den, int) and not isinstance(den, bool) and den > 0:
            return Fraction(num, den)
    raise ValueError(f"Invalid rational field {name!r}: expected [int_num, pos_int_den]")


def _verify_sperner_3sf(n: int, masks: list[int], label: str) -> tuple[bool, str, list[int]]:
    if isinstance(n, bool) or not isinstance(n, int) or n < 3 or n > 64:
        return False, f"{label}: invalid n={n!r}", []
    if not isinstance(masks, list) or len(masks) == 0:
        return False, f"{label}: empty masks", []
    limit = 1 << n
    for m in masks:
        if isinstance(m, bool) or not isinstance(m, int) or not (0 <= m < limit):
            return False, f"{label}: invalid mask {m!r}", []
    if len(set(masks)) != len(masks):
        return False, f"{label}: duplicate masks", []
    ms = sorted(masks)
    k = len(ms)
    for i in range(k):
        a = ms[i]
        buckets: dict[int, list[int]] = {}
        for j in range(i + 1, k):
            b = ms[j]
            ab = a & b
            if ab == a or ab == b:
                return False, f"{label}: antichain violated ({a}, {b})", []
            bkt = buckets.setdefault(ab, [])
            for prev in bkt:
                if (prev & b) == ab:
                    return False, f"{label}: 3-sunflower ({a}, {prev}, {b})", []
            bkt.append(b)
    return True, "", ms


def verify_erasure_certificate(data: dict[str, Any]) -> dict[str, Any]:
    """Zero-trust exact-rational verification of a Blow-Up Weighted Erasure certificate."""
    if not isinstance(data, dict):
        return {"VALID": False, "reason": "Expected JSON object"}

    try:
        inner = data["inner"]
        outer = data["outer"]
        params = data["params"]

        # 1. Verify inner hub & inner leaf
        n_hub = inner["hub_n"]
        hub_masks = inner["hub_masks"]
        sp, sq = inner["spine_ports"]
        leaf_ports = inner["leaf_ports"]
        n_leaf = inner["leaf_n"]
        leaf_masks = inner["leaf_masks"]
        leaf_attach = inner["leaf_attach"]

        ok, msg, hub_ms = _verify_sperner_3sf(n_hub, hub_masks, "inner_hub")
        if not ok:
            return {"VALID": False, "reason": msg}
        ok, msg, leaf_ms = _verify_sperner_3sf(n_leaf, leaf_masks, "inner_leaf")
        if not ok:
            return {"VALID": False, "reason": msg}

        if any(isinstance(x, bool) or not isinstance(x, int) for x in [sp, sq, leaf_attach] + list(leaf_ports)):
            return {"VALID": False, "reason": "Non-integer port index"}
        all_hub_ports = [sp, sq] + list(leaf_ports)
        if len(leaf_ports) < 1 or len(set(all_hub_ports)) != len(all_hub_ports):
            return {"VALID": False, "reason": "Hub spine and leaf ports must be distinct and non-empty"}
        if any(not (0 <= p < n_hub) for p in all_hub_ports):
            return {"VALID": False, "reason": "Hub port out of range"}
        if not (0 <= leaf_attach < n_leaf):
            return {"VALID": False, "reason": "Leaf attach port out of range"}

        # 2. Verify 100% pairwise intersection (and non-emptiness) of (n_leaf - 1)-bit leaf traces!
        s_in = n_leaf - 1
        leaf_traces: list[int] = []
        leaf_counts = [0, 0]  # leaf_counts[b] = #leaf words with attach bit == b
        for lm in leaf_ms:
            ab = (lm >> leaf_attach) & 1
            leaf_counts[ab] += 1
            tr = 0
            pos = 0
            for bit in range(n_leaf):
                if bit == leaf_attach:
                    continue
                if (lm >> bit) & 1:
                    tr |= 1 << pos
                pos += 1
            if tr == 0:
                return {"VALID": False, "reason": "Empty leaf trace"}
            leaf_traces.append(tr)

        for i in range(len(leaf_traces)):
            ti = leaf_traces[i]
            for j in range(i, len(leaf_traces)):
                if (ti & leaf_traces[j]) == 0:
                    return {"VALID": False, "reason": f"Disjoint leaf traces at ({i}, {j})"}

        # 3. Compute EXACT integer inner 2x2 transfer matrix T_in
        # Hub leaf port bit == b glues to leaf attach bit == 1 - b -> factor leaf_counts[1 - b]
        r_in = len(leaf_ports)
        c_in = n_hub - 2 - r_in
        b_in = c_in + r_in * s_in
        if b_in <= 0:
            return {"VALID": False, "reason": f"Non-positive inner step b_in={b_in}"}
        M_in = [[0, 0], [0, 0]]
        for hm in hub_ms:
            w = 1
            for lp in leaf_ports:
                w *= leaf_counts[1 - ((hm >> lp) & 1)]
            M_in[(hm >> sp) & 1][(hm >> sq) & 1] += w
        T_in = [[M_in[0][1], M_in[0][0]], [M_in[1][1], M_in[1][0]]]

        # 4. Verify outer family (Sperner + 3-SF)
        n_out = outer["n"]
        out_masks = outer["masks"]
        p_out, q_out = outer["ports"]
        ok, msg, out_ms = _verify_sperner_3sf(n_out, out_masks, "outer")
        if not ok:
            return {"VALID": False, "reason": msg}
        if any(isinstance(x, bool) or not isinstance(x, int) for x in (p_out, q_out)):
            return {"VALID": False, "reason": "Outer ports must be integers"}
        if p_out == q_out or not (0 <= p_out < n_out) or not (0 <= q_out < n_out):
            return {"VALID": False, "reason": "Invalid outer ports"}
        d_out = n_out - 2

        # 5. Parse exact rational parameters & verify sub-eigenvector + rate inequalities!
        M_blow = params["M"]
        if isinstance(M_blow, bool) or not isinstance(M_blow, int) or M_blow < 1:
            return {"VALID": False, "reason": f"Invalid blow-up M={M_blow!r}"}
        Q = _parse_frac(params["Q"], "Q")
        t = _parse_frac(params["t"], "t")
        L = _parse_frac(params["L"], "L")
        B = _parse_frac(params["B"], "B")
        R = _parse_frac(params["R"], "R")
        v_in = [_parse_frac(x, "v_in") for x in params["v_in"]]
        v_out = [_parse_frac(x, "v_out") for x in params["v_out"]]
        if len(v_in) != 2 or len(v_out) != 2:
            return {"VALID": False, "reason": "v_in and v_out must have length 2"}
        if any(x <= 0 for x in v_in + v_out):
            return {"VALID": False, "reason": "Sub-eigenvectors must be strictly positive"}
        if not (Q > 1 and R > 1 and L > 0 and B > 1 and Fraction(0) < t <= Fraction(1)):
            return {"VALID": False, "reason": "Invalid sign/range on Q, R, L, B, t"}

        # Inner Collatz-Wielandt inequality: T_in @ v_in >= L * v_in
        for i in range(2):
            lhs = T_in[i][0] * v_in[0] + T_in[i][1] * v_in[1]
            rhs = L * v_in[i]
            if lhs < rhs:
                return {"VALID": False, "reason": f"Inner transfer inequality failed at row {i}: {lhs} < {rhs}"}

        # Exact rational t-weighted outer 2x2 transfer matrix T_out(t)
        int_mask_out = ((1 << n_out) - 1) ^ (1 << p_out) ^ (1 << q_out)
        M_out = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for om in out_ms:
            ones_int = (om & int_mask_out).bit_count()
            zeros_int = d_out - ones_int
            M_out[(om >> p_out) & 1][(om >> q_out) & 1] += t ** zeros_int
        T_out = [[M_out[0][1], M_out[0][0]], [M_out[1][1], M_out[1][0]]]

        # Outer Collatz-Wielandt inequality: T_out(t) @ v_out >= B * v_out
        for i in range(2):
            lhs = T_out[i][0] * v_out[0] + T_out[i][1] * v_out[1]
            rhs = B * v_out[i]
            if lhs < rhs:
                return {"VALID": False, "reason": f"Outer transfer inequality failed at row {i}: {lhs} < {rhs}"}

        # Three exact rational inequalities of the Blow-Up Weighted Erasure Theorem:
        # (1) Tag price: t * Q^{s_in} <= M_blow
        if not (t * (Q ** s_in) <= Fraction(M_blow)):
            return {"VALID": False, "reason": "Tag price inequality t * Q^s_in <= M failed"}
        # (2) Inner rate: Q^{b_in} <= R * L
        if not ((Q ** b_in) <= R * L):
            return {"VALID": False, "reason": "Inner rate inequality Q^b_in <= R * L failed"}
        # (3) Outer rate: R^{M_blow * d_out} < B^{r_in}
        # Exact integer cross-multiplication to avoid giant Fraction reductions
        r_pow_num = R.numerator ** (M_blow * d_out)
        r_pow_den = R.denominator ** (M_blow * d_out)
        b_pow_num = B.numerator ** r_in
        b_pow_den = B.denominator ** r_in
        if not (r_pow_num * b_pow_den < b_pow_num * r_pow_den):
            return {"VALID": False, "reason": "Outer rate inequality R^(M*d_out) < B^r_in failed"}

    except Exception as exc:
        return {"VALID": False, "reason": f"Malformed certificate: {exc}"}

    raw = json.dumps(data, sort_keys=True).encode("utf-8")
    return {
        "VALID": True,
        "Q_exact": f"{Q.numerator}/{Q.denominator}",
        "Q_float": float(Q),
        "BEATS_CODE": Q > RECORD_CODE,
        "BEATS_KAWANE": Q > RECORD_KAWANE,
        "BEATS_UYAR": Q > RECORD_UYAR,
        "BEATS_TAO_LIVE": Q > RECORD_TAO_LIVE,
        "b_in": b_in,
        "r_in": r_in,
        "s_in": s_in,
        "d_out": d_out,
        "M_blow": M_blow,
        "T_in": T_in,
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def verify_file(path: str) -> dict[str, Any]:
    with open(path, "r", encoding="utf-8") as fh:
        return verify_erasure_certificate(json.load(fh))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(json.dumps({"VALID": False, "reason": "Usage: verify_erasure_cert.py <cert.json>"}))
        sys.exit(2)
    res = verify_file(sys.argv[1])
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["VALID"] else 1)
