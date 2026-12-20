module

public import C49a.Data

@[expose] public section

namespace C49aSunflower.Proof

open C49aSunflower.Trie15 C49aSunflower.Data

def eIdx (i a : State) : ℕ := i.val * 26 + a.val

def checkOne (i j k a b c : State) : Bool :=
  !allowedB i j k ||
  (allowedB a b c && (!(a == b && b == c) || (i == j && j == k))) ||
  avoid 15 (edge i a) (edge j b) (edge k c)

def checkFrom3 (i a j b : State) : List (State × State) → Bool
  | [] => true
  | (k, c) :: rest =>
    checkOne i j k a b c && checkFrom3 i a j b rest

theorem checkFrom3_spec {i a j b : State} {l : List (State × State)}
    (h : checkFrom3 i a j b l = true)
    {k c : State} (hmem : (k, c) ∈ l) :
    checkOne i j k a b c = true := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, c0⟩
    simp only [checkFrom3, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact h.1
    · exact ih h.2 htl

def checkFrom2 (s : ℕ) (i a : State) : List (State × State) → Bool
  | [] => true
  | (j, b) :: rest =>
    (if (eIdx i a + 3 * eIdx j b) % 128 != s then true
     else checkFrom3 i a j b ((j, b) :: rest)) && checkFrom2 s i a rest

theorem checkFrom2_spec {s : ℕ} {i a : State} {l : List (State × State)}
    (hpw : l.Pairwise (fun x y => eIdx x.1 x.2 < eIdx y.1 y.2))
    (h : checkFrom2 s i a l = true)
    {j b k c : State} (hm2 : (j, b) ∈ l) (hm3 : (k, c) ∈ l)
    (h23 : eIdx j b ≤ eIdx k c)
    (hs : (eIdx i a + 3 * eIdx j b) % 128 = s) :
    checkOne i j k a b c = true := by
  induction l with
  | nil => cases hm2
  | cons hd tl ih =>
    rcases hd with ⟨j0, b0⟩
    simp only [checkFrom2, Bool.and_eq_true] at h
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hm2 with heq2 | htl2
    · cases heq2
      have hms : ((eIdx i a + 3 * eIdx j b) % 128 != s) = false := by simp [hs]
      rw [hms] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact checkFrom3_spec h.1 hm3
    · have hlt2 : eIdx j0 b0 < eIdx j b := hpw.1 (j, b) htl2
      rcases List.mem_cons.mp hm3 with heq3 | htl3
      · cases heq3; omega
      · exact ih hpw.2 h.2 htl2 htl3

def checkFrom1 (s : ℕ) : List (State × State) → Bool
  | [] => true
  | (i, a) :: rest =>
    checkFrom2 s i a ((i, a) :: rest) && checkFrom1 s rest

theorem checkFrom1_spec {s : ℕ} {l : List (State × State)}
    (hpw : l.Pairwise (fun x y => eIdx x.1 x.2 < eIdx y.1 y.2))
    (h : checkFrom1 s l = true)
    {i a j b k c : State} (hm1 : (i, a) ∈ l) (hm2 : (j, b) ∈ l) (hm3 : (k, c) ∈ l)
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hs : (eIdx i a + 3 * eIdx j b) % 128 = s) :
    checkOne i j k a b c = true := by
  induction l with
  | nil => cases hm1
  | cons hd tl ih =>
    rcases hd with ⟨i0, a0⟩
    simp only [checkFrom1, Bool.and_eq_true] at h
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hm1 with heq1 | htl1
    · cases heq1
      exact checkFrom2_spec (List.pairwise_cons.mpr hpw) h.1 hm2 hm3 h23 hs
    · have hlt1 : eIdx i0 a0 < eIdx i a := hpw.1 (i, a) htl1
      rcases List.mem_cons.mp hm2 with heq2 | htl2
      · cases heq2; omega
      · rcases List.mem_cons.mp hm3 with heq3 | htl3
        · cases heq3; omega
        · exact ih hpw.2 h.2 htl1 htl2 htl3

def checkOrderedShard (s : ℕ) : Bool := checkFrom1 s nonEmptyEdges

theorem nonEmptyEdges_pairwise :
    nonEmptyEdges.Pairwise (fun x y => eIdx x.1 x.2 < eIdx y.1 y.2) := by
  decide +kernel

theorem mem_nonEmptyEdges : ∀ i a : State, M i a ≠ 0 → (i, a) ∈ nonEmptyEdges := by
  decide +kernel

theorem checkOrderedShard_spec {s : ℕ} (h : checkOrderedShard s = true)
    {i j k a b c : State}
    (hm1 : M i a ≠ 0) (hm2 : M j b ≠ 0) (hm3 : M k c ≠ 0)
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hs : (eIdx i a + 3 * eIdx j b) % 128 = s) :
    checkOne i j k a b c = true :=
  checkFrom1_spec nonEmptyEdges_pairwise h
    (mem_nonEmptyEdges i a hm1) (mem_nonEmptyEdges j b hm2) (mem_nonEmptyEdges k c hm3)
    h12 h23 hs

end C49aSunflower.Proof
