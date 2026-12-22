# Constant 49a v2 Replay Guide (`> 1571690106924587929 / 10^18`)

This directory contains the self-contained v2 lower-bound certificate and standalone zero-float, zero-assert Python 3 stdlib verifier for [`teorth/optimizationproblems` Constant 49a](https://github.com/teorth/optimizationproblems/blob/main/constants/49a.md) (`[Kamieth2026-49a-v2]`).

## Summary of Certified Result

- **Exact proven rational lower bound:** $C_{49} = \mu_3^{\mathrm{S}} > \dfrac{1571690106924587929}{10^{18}} = 1.571690106924587929$
- **Automaton geometry:** 44 states, 563 non-empty edges, 18,846 15-bit words (`+13` states, `+303` edges, `+9,646` words over `[Tir2026-49a-v3]`; `+18` states, `+345` edges, `+10,241` words over `[Kamieth2026-49a]`)
- **Gain over prior frontier:**
  - `$+2.49582469294 \times 10^{-7}$` over `[Tir2026-49a-v3]` (`1.571689857342118635*`, **86.9×** `[Tir2026-49a-v3]`'s gain over `[Kamieth2026-49a]`)
  - `$+2.52454507801 \times 10^{-7}$` over `[Kamieth2026-49a]` (`1.571689854470080128`)
  - `$+2.99706200407 \times 10^{-7}$` over `[Tir2026-49a-v2]` (`1.571689807218387522`)
- **Minimal forward-closed reachable symmetric relation $R$:** `4,873` sorted state triples (`26,507` ordered state triples), `7,199,531` edge triples checked from scratch via MSB-first flat binary tries, `0` violations, `(0, 1, 1)` unreachable, every edge strongly 3-sunflower-free (Sperner + 3-SF), same-destination injectivity satisfied.
- **Exact integer Collatz–Wielandt Perron sub-eigenvector:**
  - $P = 882071504525995427459103810$, $Q = 10^{24}$ ($\rho(M) \ge P/Q = 882.07150452599542745910381$)
  - $K_0 = 3$, $\min_i (M^3 \mathbf{1}_{\{0,1\}})_i = 90$, $D = 2190370304719960$
  - Exact big-integer 15th-power inequality: $1571690106924587929^{15} \cdot 10^{24} < 882071504525995427459103810 \cdot (10^{18})^{15}$

## How It Was Discovered

Starting from the 31-state `[Tir2026-49a-v3]` automaton (`1.571689857342118635*`), we ran a 13-round multi-regime hyper-oracle expansion (`s = 31..43`):
1. **Bitset-oracle global candidate scan (`32,768` words × all high-$v$ destinations):** Scores every 15-bit word across all popcounts (`0..15`) against precomputed incoming/outgoing $R \to R_{\max}$ conflict bitsets, discovering high-popcount (`pc = 11..13`) bridge seeds (notably `s = 31, 32, 40, 43`, including `pc = 13` seed `w = 30711` on `s = 43 -> 0` yielding `108` incoming and `701` outgoing words for `+7.489e-9` in a single state) that create a compounding strongly connected core with states `10, 11, 12, 13, 18, 28`.
2. **Seven-regime incoming-threshold sweep (`u_thresh` + `G_outbundle`):** Sweeps incoming Perron-weight thresholds (`u_thresh in {0, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2}` plus outgoing-bundle prioritization) so tiny-$u$ incoming edges do not choke high-$v$ outgoing capacity, packed via union-bitmap multi-start greedy + 1-to-2 local swap + CP-SAT and validated by exact incremental BFS (`R -> R_max`).
3. **Asymmetric free-word harvesting:** After each state addition, harvests additional safe words on existing edges across the `R_min` vs. `R_max` gap.

## Instant Zero-Trust Replay (Python 3 stdlib, ~80 s)

```bash
# 1. Zero-float, zero-assert (-O) v2 verifier + 8/8 planted-error negative controls
python3 -O v2/verify_automaton_v2.py v2/best_automaton_cert.json --controls

# 2. Cross-check with unmodified v1 verifier (separate implementation, no bitmask pre-filter)
python3 trophy2_automaton/verify_automaton.py v2/best_automaton_cert.json
```

Verbatim replay output is recorded in [`v2/replay.log`](replay.log).

## Exact File Checksums (LF / Git Blob SHA-256)

| File | Bytes | SHA-256 |
|---|---:|---|
| `v2/best_automaton_cert.json` | 150,301 | `5f7c3fa1009946d862010f02e06d6382078b543ea9b1f8afb5c226f6e8242d74` |
| `v2/verify_automaton_v2.py` | 14,977 | `fdd0977bff30da5d68572b7cb98d737ed431432c7935b8638ded81d7d9c3ab4c` |
| Canonical JSON (`json.dumps(data, sort_keys=True)`) | — | `f8d4daba179f982c7982d6c1d3c2ff063ae1c3c843bcbc94d376833e6bc8bfc4` |

## Upstream Attribution & AI Disclosure

Builds upon the 15-bit Kirschenman–Du multi-state walk reduction (Palomar-certified in `[DuC492026b]`, `PALOMAR-2026-12-16-000034 v2`) and collaborative progression `[KirC492026b] -> [DuC492026b] -> [NW2026-49a] -> [GuptaC492026b] -> [ArifuddinC492026] -> [Tir2026-49a-v2] -> [Kamieth2026-49a] -> [Tir2026-49a-v3]`. Prepared under Felix Kamieth's direction, review, and verification with AI research and coding assistance (Google Antigravity / Gemini). Independent third-party replay is welcome.
