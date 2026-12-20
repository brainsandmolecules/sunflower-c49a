module

public import C49a.Proof


@[expose] public section

namespace C49aSunflower

theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) :=
  C49aSunflower.Proof.c49a_sunflower_lower_bound

end C49aSunflower
