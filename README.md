# Erdős–Szemerédi 3-Sunflower-Free Capacity (Constant 49a): Verified Lower-Bound Certificates

**Author:** Felix Kamieth (`@brainsandmolecules`)  
**Interactive Visual Explainer (GitHub Pages):** https://brainsandmolecules.github.io/sunflower-c49a/

This repository contains **two standalone, zero-trust, exact-arithmetic verified lower-bound certificates** for the Erdős–Szemerédi $3$-sunflower-free capacity $C_{49} = \mu_3^{\mathrm{S}} = \lim_{n \to \infty} f(n)^{1/n}$ (Constant 49a on [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems/blob/main/constants/49a.md)):

| Certificate | Exact Proven Lower Bound | Architecture | Provenance |
|---|---|---|---|
| **Trophy #2 — 26-State 15-Bit Automaton** (`[Kamieth2026-49a]`) | **$> \dfrac{1571689854470080128}{10^{18}} = 1.571689854470080128$** | 26 states, 218 edges, 8,605 15-bit words ($\|R\| = 980$, 359,183 edge triples checked, $\rho(M) \ge 882.069379272332265356576439$) | Strictly beats `Tir2026-49a-v2` (`1.571689807218387522`, $+4.725 \times 10^{-8}$). Extends the public `[KirC492026b] → [DuC492026b] → [NW2026-49a] → [GuptaC492026b] → [ArifuddinC492026] → [Tir2026-49a-v2]` 15-bit automaton lineage. |
| **Trophy #1 — Clean-Room Blow-Up Weighted Erasure** (`[Kamieth2026-49a-erasure]`) | **$> \dfrac{157075037}{10^{8}} = 1.57075037$** | 8-bit hub (27 sets) + $2 \times$ 11-bit Hadamard leaf (121 sets, 100% intersecting 10-bit traces) + 12-bit Paley Hadamard `3-(12,6,2)` outer chain (187 sets), $M = 61$ | **100% clean-room from scratch** (zero upstream word lists). Strictly beats `GuptaC492026` (`1.57059386`), `KawaneC492026b` (`1.57065948`), and `UyaC492026` (`1.57073277`). |

---

## Instant Zero-Trust Verification (Python 3 stdlib ~5s + Lean 4.36.0 Kernel Proof)

1. **Lean 4.36.0 Kernel Proof (`lean/`, CC BY-NC-SA 4.0):**
   Proves `C49aSunflower.c49a_sunflower_lower_bound` (`C49aSunflower.recordBound := 1571689854470080128 / 10 ^ 18 < sunflowerCapacity` and `∀ᶠ n, recordBound ^ n < maxSunflowerFree n`) completely inside the Lean 4.36.0 kernel (`decide +kernel` across 128 shards in `C49a/Check0..Check15`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, enforced by `#guard_msgs` in `lean/AxiomAudit.lean`). See [`lean/README.md`](lean/README.md) and [`lean/BUILD_LOG.txt`](lean/BUILD_LOG.txt).
2. **Standalone Pure-Integer Python 3 stdlib Verifiers (zero external dependencies):**

```bash
# 1. Verify Trophy #2 (26-state 15-bit automaton: > 1.571689854470080128)
python trophy2_automaton/verify_automaton.py trophy2_automaton/best_automaton_cert.json

# 2. Verify Trophy #1 (clean-room Blow-Up Weighted Erasure: > 1.57075037)
python trophy1_erasure/verify_erasure_cert.py trophy1_erasure/best_erasure_cert.json

# 3. Run full adversarial tamper suite (verifies both trophies + rejects 16/16 planted cheats)
python tests/test_verify_all.py
```

### What Each Verifier Checks From Scratch
- **`verify_automaton.py`** (Trophy #2): Ignores any precomputed reachability table; builds flat binary tries for all 218 edges; recomputes the exact minimal forward-closed symmetric reachable state-triple closure $R$ via BFS from `{(0,0,0), (0,0,1), (1,1,1)}` (`980` reachable sorted triples, `359,183` edge triples checked); verifies `(0,1,1)` is unreachable, every edge is strongly 3-SF (Sperner + 3-sunflower-free), and same-destination injectivity holds; verifies exact big-integer Collatz–Wielandt inequalities $P v_i \le Q (M v)_i$, $v_i \le D (M^{K_0}\mathbf{1}_{\{0,1\}})_i$, and $\text{bound\_num}^{15} \cdot Q < P \cdot \text{bound\_den}^{15}$.
- **`verify_erasure_cert.py`** (Trophy #1): Verifies Sperner + 3-SF of `inner_hub`, `inner_leaf`, and `outer`; verifies non-emptiness and 100% pairwise intersection of all 121 10-bit leaf traces (`0` disjoint pairs out of `7,260`); recomputes exact integer $T_{\text{in}}$ and exact `fractions.Fraction` $T_{\text{out}}(t)$; verifies exact rational Collatz–Wielandt inequalities and all three Blow-Up Weighted Erasure inequalities $t Q^{s_{\text{in}}} \le M$, $Q^{b_{\text{in}}} \le R L$, and $R^{M d_{\text{out}}} < B^{r_{\text{in}}}$.

---

## Key Algorithmic Discoveries Behind Trophy #2

1. **Asymmetric $R \to R_{\max}$ Free-Word Harvest:** On the 21-state `Tir2026-49a-v2` automaton, backward pruning yields $|R_{\max}| = 1{,}060$ safe sorted triples, while forward BFS from start triples only ever reaches $|R| = 587$ triples—a 473-triple gap. Screening candidate words against $(R \to R_{\max})$ instead of conservative $(R_{\max} \to R_{\max})$ immediately harvested **+115 free words across 19 existing edges**, strictly surpassing `1.571689807218387522` before adding a single new state.
2. **Exhaustive 32,768-Word Low-Popcount Funnel & Multi-Hop State Expansion:** Because dense core words (popcount `8–11`) rarely satisfy $(w_2 \mathbin{\&} w_3) \subseteq w$ for sparse words (popcount `0–4`), exhaustively scoring all `32,768` 15-bit words per anchor under $(R, R_{\max})$ unlocked **5 new states (`21..25`, `+1,198` additional words)**—highlighted by **State 23** (seeded by popcount-3 word `37 = 000000000100101` into State 3), which grew to `429` outgoing words with the 4th-highest right Perron weight ($v_{23} \approx 0.2457$) and opened the multi-hop bridge `0 → 3 → 22 → 23 → {0, 1}`.

---

## Checksums (SHA-256)

| File | File SHA-256 | Canonical JSON SHA-256 (printed by verifier) |
|---|---|---|
| `trophy2_automaton/best_automaton_cert.json` | `b61b86a2b145fddbeb813c46ebedf6a82b4f403e3be7646de286940365eb577f` | `b1909dfa87fa2ed53f7eabe9f037c606b2f4ce639d6233a8554021aee09afa23` |
| `trophy1_erasure/best_erasure_cert.json` | `93b6b89f11dd45cc8f00de0c1d2c946d4083423f58a00bbd2afcd151b409bc13` | `c46a480000b3a5911d264334d8da939210078a507a9ea17faf79f2f0603867a4` |
| `trophy2_automaton/verify_automaton.py` | `fa1465798894320d45a6132b2242b967bbecf56ee04309715893e443ea3748e2` | — |
| `trophy1_erasure/verify_erasure_cert.py` | `78ac9c48630ad2f6d0e51af3e5e1215c3e01e9d6ca8fbd093e020bc42518b713` | — |
| `lean/C49a/Data.lean` | `89afff95f24732c6e781f9f1835b568c57e5034587b0fc2a110b0f8bf4fc16a5` | — |
| `lean/C49a/Proof.lean` | `e450d7c9535dc58dbdb26d8037510be5b03884efdbf361c406882db8d9ff6676` | — |

---

## Attribution & AI Disclosure

- **Upstream Lineage (Trophy #2):** Builds upon the 15-bit Kirschenman–Du multi-state automaton reduction and collaborative progression `[KirC492026b] → [DuC492026b] → [NW2026-49a] → [GuptaC492026b] → [ArifuddinC492026] → [Tir2026-49a-v2]` (relying on the Palomar-certified 15-bit walk reduction of `[DuC492026b]`).
- **Clean-Room Lineage (Trophy #1):** Independent from-scratch construction inspired by the opposite-port gluing theorem of `[DEGKM1997]` and weighted erasure patterns of `[UyaC492026]`, using zero external word lists.
- **AI Assistance Disclosure:** Prepared under Felix Kamieth's direction, review, and verification with AI coding and research assistance (Google Antigravity / Gemini) for search algorithms, standalone pure-integer verifiers, adversarial tests, and exposition. Independent third-party replay is welcome!
