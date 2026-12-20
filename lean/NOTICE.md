# Attribution and Licensing Notice (`lean/`)

The Lean 4 formalization files in this `lean/` directory are adapted from the public 15-bit Kirschenman–Du–Wright–Gupta Lean 4 project (`mnn31/sunflower-49a`, commit `4620c3bfea0f2191023426e3cb5e6d4dea30e005`, `ship/49a-v3-lean`), which is licensed under **CC BY-NC-SA 4.0 (ShareAlike)** (see `LICENSE` and `THIRD_PARTY_NOTICES-upstream.md`).

Accordingly, this `lean/` directory is distributed under **CC BY-NC-SA 4.0** (while the independent Python verifiers, certificates, tests, and interactive web explainer elsewhere in this repository remain MIT-licensed).

### Modifications by Felix Kamieth (20 Dec 2026)
- Replaced `C49a/Data.lean` with the 26-state, 218-edge, 8,605-word 15-bit automaton (`[Kamieth2026-49a]`, `980` reachable sorted state triples, exact 24-digit integer Collatz–Wielandt sub-eigenvector, `K0 = 3`), using compact per-row dispatch (`edgeRow_0..25`, `MRow_0..25`, `allowedRow`).
- Generalized `C49a/CheckBase.lean` to a tail-recursive suffix scan over the strictly ordered 218-element `nonEmptyEdges` list partitioned into 128 kernel-checked `decide +kernel` shards across `C49a/Check0.lean`–`C49a/Check15.lean`.
- Updated `C49a/Defs.lean` and `C49a/Proof.lean` for `recordBound := 1571689854470080128 / 10 ^ 18` (`> 1.571689854470080128`), `O(1)` symmetry via `sort3`, and memoized `K0 = 3` cover verification; removed the `sorry`-bearing challenge template so all 25 `.lean` files contain zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or `native_decide`.
- Prepared with AI coding and formalization assistance (Google Antigravity / Gemini) under Felix Kamieth's direction, review, and verification.
