# Lean 4.36.0 Kernel Proof: `C_49 > 1571689854470080128 / 10^18`

Machine-checked Lean 4.36.0 proof (Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of:

```lean
C49aSunflower.c49a_sunflower_lower_bound :
    C49aSunflower.recordBound < C49aSunflower.sunflowerCapacity ∧
    ∀ᶠ (n : ℕ) in Filter.atTop,
      C49aSunflower.recordBound ^ n < ↑(C49aSunflower.maxSunflowerFree n)

def C49aSunflower.recordBound : ℝ := 1571689854470080128 / 10 ^ 18
```

## Verification Guarantees
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]` (enforced via `#guard_msgs` in `AxiomAudit.lean`).
- **Pure kernel reduction (`decide +kernel`):** All 128 shards across `C49a/Check0.lean`–`C49a/Check15.lean`, `clean_edges`, `sizes_eq`, `perron_step_ok`, `init_cover_ok`, and `rate_ineq_ok` are checked directly by Lean's kernel—zero `native_decide` (`Lean.ofReduceBool`), zero `sorry`, zero `admit`, zero custom axioms across all 25 `.lean` files.
- **License:** CC BY-NC-SA 4.0 (ShareAlike), derived from `[KirC492026b]` / `[DuC492026b]` / `[NW2026-49a]` / `[GuptaC492026b]`; see `LICENSE`, `NOTICE.md`, and `THIRD_PARTY_NOTICES-upstream.md`.

## Reproduce Locally
```bash
cd lean
lake exe cache get
# Build in memory-safe 4-file waves (~7 GB RAM peak) or run `lake build` directly on >=32 GB machines:
lake build C49a.Check0 C49a.Check1 C49a.Check2 C49a.Check3
lake build C49a.Check4 C49a.Check5 C49a.Check6 C49a.Check7
lake build C49a.Check8 C49a.Check9 C49a.Check10 C49a.Check11
lake build C49a.Check12 C49a.Check13 C49a.Check14 C49a.Check15
lake build Solution AxiomAudit
lake env lean AxiomAudit.lean
```
