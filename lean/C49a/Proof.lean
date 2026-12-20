module

public import C49a.Data
public import C49a.Automaton
public import C49a.Check0
public import C49a.Check1
public import C49a.Check2
public import C49a.Check3
public import C49a.Check4
public import C49a.Check5
public import C49a.Check6
public import C49a.Check7
public import C49a.Check8
public import C49a.Check9
public import C49a.Check10
public import C49a.Check11
public import C49a.Check12
public import C49a.Check13
public import C49a.Check14
public import C49a.Check15

@[expose] public section

namespace C49aSunflower.Proof

open C49aSunflower C49aSunflower.Gluing C49aSunflower.Trie15 C49aSunflower.Automaton C49aSunflower.Data

theorem clean_edges : ∀ i j : State, safe 15 (edge i j) = true := by decide +kernel
theorem sizes_eq : ∀ i j : State, size (edge i j) = M i j := by decide +kernel
theorem allowed_diag : ∀ i : State, allowed i i i := by decide +kernel

theorem sort3_symm_12 (a b c : ℕ) : sort3 a b c = sort3 b a c := by
  unfold sort3
  dsimp only
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    repeat (first | split_ifs | simp_all) <;> try omega

theorem sort3_symm_23 (a b c : ℕ) : sort3 a b c = sort3 a c b := by
  unfold sort3
  dsimp only
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    repeat (first | split_ifs | simp_all) <;> try omega

theorem allowed_symm_12 : ∀ i j k : State, allowed i j k → allowed j i k := by
  intro i j k h
  unfold allowed allowedB at *
  rwa [sort3_symm_12] at h

theorem allowed_symm_23 : ∀ i j k : State, allowed i j k → allowed i k j := by
  intro i j k h
  unfold allowed allowedB at *
  rwa [sort3_symm_23] at h

theorem checkOrdered_spec {i j k a b c : State}
    (hm1 : M i a ≠ 0) (hm2 : M j b ≠ 0) (hm3 : M k c ≠ 0)
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c) :
    checkOne i j k a b c = true := by
  have hlt : (eIdx i a + 3 * eIdx j b) % 128 < 128 := Nat.mod_lt _ (by omega)
  match h : (eIdx i a + 3 * eIdx j b) % 128 with
  | 0 => exact checkOrderedShard_spec checkOrdered_shard000 hm1 hm2 hm3 h12 h23 h
  | 1 => exact checkOrderedShard_spec checkOrdered_shard001 hm1 hm2 hm3 h12 h23 h
  | 2 => exact checkOrderedShard_spec checkOrdered_shard002 hm1 hm2 hm3 h12 h23 h
  | 3 => exact checkOrderedShard_spec checkOrdered_shard003 hm1 hm2 hm3 h12 h23 h
  | 4 => exact checkOrderedShard_spec checkOrdered_shard004 hm1 hm2 hm3 h12 h23 h
  | 5 => exact checkOrderedShard_spec checkOrdered_shard005 hm1 hm2 hm3 h12 h23 h
  | 6 => exact checkOrderedShard_spec checkOrdered_shard006 hm1 hm2 hm3 h12 h23 h
  | 7 => exact checkOrderedShard_spec checkOrdered_shard007 hm1 hm2 hm3 h12 h23 h
  | 8 => exact checkOrderedShard_spec checkOrdered_shard08 hm1 hm2 hm3 h12 h23 h
  | 9 => exact checkOrderedShard_spec checkOrdered_shard09 hm1 hm2 hm3 h12 h23 h
  | 10 => exact checkOrderedShard_spec checkOrdered_shard10 hm1 hm2 hm3 h12 h23 h
  | 11 => exact checkOrderedShard_spec checkOrdered_shard11 hm1 hm2 hm3 h12 h23 h
  | 12 => exact checkOrderedShard_spec checkOrdered_shard12 hm1 hm2 hm3 h12 h23 h
  | 13 => exact checkOrderedShard_spec checkOrdered_shard13 hm1 hm2 hm3 h12 h23 h
  | 14 => exact checkOrderedShard_spec checkOrdered_shard14 hm1 hm2 hm3 h12 h23 h
  | 15 => exact checkOrderedShard_spec checkOrdered_shard15 hm1 hm2 hm3 h12 h23 h
  | 16 => exact checkOrderedShard_spec checkOrdered_shard16 hm1 hm2 hm3 h12 h23 h
  | 17 => exact checkOrderedShard_spec checkOrdered_shard17 hm1 hm2 hm3 h12 h23 h
  | 18 => exact checkOrderedShard_spec checkOrdered_shard18 hm1 hm2 hm3 h12 h23 h
  | 19 => exact checkOrderedShard_spec checkOrdered_shard19 hm1 hm2 hm3 h12 h23 h
  | 20 => exact checkOrderedShard_spec checkOrdered_shard20 hm1 hm2 hm3 h12 h23 h
  | 21 => exact checkOrderedShard_spec checkOrdered_shard21 hm1 hm2 hm3 h12 h23 h
  | 22 => exact checkOrderedShard_spec checkOrdered_shard22 hm1 hm2 hm3 h12 h23 h
  | 23 => exact checkOrderedShard_spec checkOrdered_shard23 hm1 hm2 hm3 h12 h23 h
  | 24 => exact checkOrderedShard_spec checkOrdered_shard24 hm1 hm2 hm3 h12 h23 h
  | 25 => exact checkOrderedShard_spec checkOrdered_shard25 hm1 hm2 hm3 h12 h23 h
  | 26 => exact checkOrderedShard_spec checkOrdered_shard26 hm1 hm2 hm3 h12 h23 h
  | 27 => exact checkOrderedShard_spec checkOrdered_shard27 hm1 hm2 hm3 h12 h23 h
  | 28 => exact checkOrderedShard_spec checkOrdered_shard28 hm1 hm2 hm3 h12 h23 h
  | 29 => exact checkOrderedShard_spec checkOrdered_shard29 hm1 hm2 hm3 h12 h23 h
  | 30 => exact checkOrderedShard_spec checkOrdered_shard30 hm1 hm2 hm3 h12 h23 h
  | 31 => exact checkOrderedShard_spec checkOrdered_shard31 hm1 hm2 hm3 h12 h23 h
  | 32 => exact checkOrderedShard_spec checkOrdered_shard32 hm1 hm2 hm3 h12 h23 h
  | 33 => exact checkOrderedShard_spec checkOrdered_shard33 hm1 hm2 hm3 h12 h23 h
  | 34 => exact checkOrderedShard_spec checkOrdered_shard34 hm1 hm2 hm3 h12 h23 h
  | 35 => exact checkOrderedShard_spec checkOrdered_shard35 hm1 hm2 hm3 h12 h23 h
  | 36 => exact checkOrderedShard_spec checkOrdered_shard36 hm1 hm2 hm3 h12 h23 h
  | 37 => exact checkOrderedShard_spec checkOrdered_shard37 hm1 hm2 hm3 h12 h23 h
  | 38 => exact checkOrderedShard_spec checkOrdered_shard38 hm1 hm2 hm3 h12 h23 h
  | 39 => exact checkOrderedShard_spec checkOrdered_shard39 hm1 hm2 hm3 h12 h23 h
  | 40 => exact checkOrderedShard_spec checkOrdered_shard040 hm1 hm2 hm3 h12 h23 h
  | 41 => exact checkOrderedShard_spec checkOrdered_shard041 hm1 hm2 hm3 h12 h23 h
  | 42 => exact checkOrderedShard_spec checkOrdered_shard042 hm1 hm2 hm3 h12 h23 h
  | 43 => exact checkOrderedShard_spec checkOrdered_shard043 hm1 hm2 hm3 h12 h23 h
  | 44 => exact checkOrderedShard_spec checkOrdered_shard044 hm1 hm2 hm3 h12 h23 h
  | 45 => exact checkOrderedShard_spec checkOrdered_shard045 hm1 hm2 hm3 h12 h23 h
  | 46 => exact checkOrderedShard_spec checkOrdered_shard046 hm1 hm2 hm3 h12 h23 h
  | 47 => exact checkOrderedShard_spec checkOrdered_shard047 hm1 hm2 hm3 h12 h23 h
  | 48 => exact checkOrderedShard_spec checkOrdered_shard048 hm1 hm2 hm3 h12 h23 h
  | 49 => exact checkOrderedShard_spec checkOrdered_shard049 hm1 hm2 hm3 h12 h23 h
  | 50 => exact checkOrderedShard_spec checkOrdered_shard050 hm1 hm2 hm3 h12 h23 h
  | 51 => exact checkOrderedShard_spec checkOrdered_shard051 hm1 hm2 hm3 h12 h23 h
  | 52 => exact checkOrderedShard_spec checkOrdered_shard052 hm1 hm2 hm3 h12 h23 h
  | 53 => exact checkOrderedShard_spec checkOrdered_shard053 hm1 hm2 hm3 h12 h23 h
  | 54 => exact checkOrderedShard_spec checkOrdered_shard054 hm1 hm2 hm3 h12 h23 h
  | 55 => exact checkOrderedShard_spec checkOrdered_shard055 hm1 hm2 hm3 h12 h23 h
  | 56 => exact checkOrderedShard_spec checkOrdered_shard056 hm1 hm2 hm3 h12 h23 h
  | 57 => exact checkOrderedShard_spec checkOrdered_shard057 hm1 hm2 hm3 h12 h23 h
  | 58 => exact checkOrderedShard_spec checkOrdered_shard058 hm1 hm2 hm3 h12 h23 h
  | 59 => exact checkOrderedShard_spec checkOrdered_shard059 hm1 hm2 hm3 h12 h23 h
  | 60 => exact checkOrderedShard_spec checkOrdered_shard060 hm1 hm2 hm3 h12 h23 h
  | 61 => exact checkOrderedShard_spec checkOrdered_shard061 hm1 hm2 hm3 h12 h23 h
  | 62 => exact checkOrderedShard_spec checkOrdered_shard062 hm1 hm2 hm3 h12 h23 h
  | 63 => exact checkOrderedShard_spec checkOrdered_shard063 hm1 hm2 hm3 h12 h23 h
  | 64 => exact checkOrderedShard_spec checkOrdered_shard064 hm1 hm2 hm3 h12 h23 h
  | 65 => exact checkOrderedShard_spec checkOrdered_shard065 hm1 hm2 hm3 h12 h23 h
  | 66 => exact checkOrderedShard_spec checkOrdered_shard066 hm1 hm2 hm3 h12 h23 h
  | 67 => exact checkOrderedShard_spec checkOrdered_shard067 hm1 hm2 hm3 h12 h23 h
  | 68 => exact checkOrderedShard_spec checkOrdered_shard068 hm1 hm2 hm3 h12 h23 h
  | 69 => exact checkOrderedShard_spec checkOrdered_shard069 hm1 hm2 hm3 h12 h23 h
  | 70 => exact checkOrderedShard_spec checkOrdered_shard070 hm1 hm2 hm3 h12 h23 h
  | 71 => exact checkOrderedShard_spec checkOrdered_shard071 hm1 hm2 hm3 h12 h23 h
  | 72 => exact checkOrderedShard_spec checkOrdered_shard072 hm1 hm2 hm3 h12 h23 h
  | 73 => exact checkOrderedShard_spec checkOrdered_shard073 hm1 hm2 hm3 h12 h23 h
  | 74 => exact checkOrderedShard_spec checkOrdered_shard074 hm1 hm2 hm3 h12 h23 h
  | 75 => exact checkOrderedShard_spec checkOrdered_shard075 hm1 hm2 hm3 h12 h23 h
  | 76 => exact checkOrderedShard_spec checkOrdered_shard076 hm1 hm2 hm3 h12 h23 h
  | 77 => exact checkOrderedShard_spec checkOrdered_shard077 hm1 hm2 hm3 h12 h23 h
  | 78 => exact checkOrderedShard_spec checkOrdered_shard078 hm1 hm2 hm3 h12 h23 h
  | 79 => exact checkOrderedShard_spec checkOrdered_shard079 hm1 hm2 hm3 h12 h23 h
  | 80 => exact checkOrderedShard_spec checkOrdered_shard080 hm1 hm2 hm3 h12 h23 h
  | 81 => exact checkOrderedShard_spec checkOrdered_shard081 hm1 hm2 hm3 h12 h23 h
  | 82 => exact checkOrderedShard_spec checkOrdered_shard082 hm1 hm2 hm3 h12 h23 h
  | 83 => exact checkOrderedShard_spec checkOrdered_shard083 hm1 hm2 hm3 h12 h23 h
  | 84 => exact checkOrderedShard_spec checkOrdered_shard084 hm1 hm2 hm3 h12 h23 h
  | 85 => exact checkOrderedShard_spec checkOrdered_shard085 hm1 hm2 hm3 h12 h23 h
  | 86 => exact checkOrderedShard_spec checkOrdered_shard086 hm1 hm2 hm3 h12 h23 h
  | 87 => exact checkOrderedShard_spec checkOrdered_shard087 hm1 hm2 hm3 h12 h23 h
  | 88 => exact checkOrderedShard_spec checkOrdered_shard088 hm1 hm2 hm3 h12 h23 h
  | 89 => exact checkOrderedShard_spec checkOrdered_shard089 hm1 hm2 hm3 h12 h23 h
  | 90 => exact checkOrderedShard_spec checkOrdered_shard090 hm1 hm2 hm3 h12 h23 h
  | 91 => exact checkOrderedShard_spec checkOrdered_shard091 hm1 hm2 hm3 h12 h23 h
  | 92 => exact checkOrderedShard_spec checkOrdered_shard092 hm1 hm2 hm3 h12 h23 h
  | 93 => exact checkOrderedShard_spec checkOrdered_shard093 hm1 hm2 hm3 h12 h23 h
  | 94 => exact checkOrderedShard_spec checkOrdered_shard094 hm1 hm2 hm3 h12 h23 h
  | 95 => exact checkOrderedShard_spec checkOrdered_shard095 hm1 hm2 hm3 h12 h23 h
  | 96 => exact checkOrderedShard_spec checkOrdered_shard096 hm1 hm2 hm3 h12 h23 h
  | 97 => exact checkOrderedShard_spec checkOrdered_shard097 hm1 hm2 hm3 h12 h23 h
  | 98 => exact checkOrderedShard_spec checkOrdered_shard098 hm1 hm2 hm3 h12 h23 h
  | 99 => exact checkOrderedShard_spec checkOrdered_shard099 hm1 hm2 hm3 h12 h23 h
  | 100 => exact checkOrderedShard_spec checkOrdered_shard100 hm1 hm2 hm3 h12 h23 h
  | 101 => exact checkOrderedShard_spec checkOrdered_shard101 hm1 hm2 hm3 h12 h23 h
  | 102 => exact checkOrderedShard_spec checkOrdered_shard102 hm1 hm2 hm3 h12 h23 h
  | 103 => exact checkOrderedShard_spec checkOrdered_shard103 hm1 hm2 hm3 h12 h23 h
  | 104 => exact checkOrderedShard_spec checkOrdered_shard104 hm1 hm2 hm3 h12 h23 h
  | 105 => exact checkOrderedShard_spec checkOrdered_shard105 hm1 hm2 hm3 h12 h23 h
  | 106 => exact checkOrderedShard_spec checkOrdered_shard106 hm1 hm2 hm3 h12 h23 h
  | 107 => exact checkOrderedShard_spec checkOrdered_shard107 hm1 hm2 hm3 h12 h23 h
  | 108 => exact checkOrderedShard_spec checkOrdered_shard108 hm1 hm2 hm3 h12 h23 h
  | 109 => exact checkOrderedShard_spec checkOrdered_shard109 hm1 hm2 hm3 h12 h23 h
  | 110 => exact checkOrderedShard_spec checkOrdered_shard110 hm1 hm2 hm3 h12 h23 h
  | 111 => exact checkOrderedShard_spec checkOrdered_shard111 hm1 hm2 hm3 h12 h23 h
  | 112 => exact checkOrderedShard_spec checkOrdered_shard112 hm1 hm2 hm3 h12 h23 h
  | 113 => exact checkOrderedShard_spec checkOrdered_shard113 hm1 hm2 hm3 h12 h23 h
  | 114 => exact checkOrderedShard_spec checkOrdered_shard114 hm1 hm2 hm3 h12 h23 h
  | 115 => exact checkOrderedShard_spec checkOrdered_shard115 hm1 hm2 hm3 h12 h23 h
  | 116 => exact checkOrderedShard_spec checkOrdered_shard116 hm1 hm2 hm3 h12 h23 h
  | 117 => exact checkOrderedShard_spec checkOrdered_shard117 hm1 hm2 hm3 h12 h23 h
  | 118 => exact checkOrderedShard_spec checkOrdered_shard118 hm1 hm2 hm3 h12 h23 h
  | 119 => exact checkOrderedShard_spec checkOrdered_shard119 hm1 hm2 hm3 h12 h23 h
  | 120 => exact checkOrderedShard_spec checkOrdered_shard120 hm1 hm2 hm3 h12 h23 h
  | 121 => exact checkOrderedShard_spec checkOrdered_shard121 hm1 hm2 hm3 h12 h23 h
  | 122 => exact checkOrderedShard_spec checkOrdered_shard122 hm1 hm2 hm3 h12 h23 h
  | 123 => exact checkOrderedShard_spec checkOrdered_shard123 hm1 hm2 hm3 h12 h23 h
  | 124 => exact checkOrderedShard_spec checkOrdered_shard124 hm1 hm2 hm3 h12 h23 h
  | 125 => exact checkOrderedShard_spec checkOrdered_shard125 hm1 hm2 hm3 h12 h23 h
  | 126 => exact checkOrderedShard_spec checkOrdered_shard126 hm1 hm2 hm3 h12 h23 h
  | 127 => exact checkOrderedShard_spec checkOrdered_shard127 hm1 hm2 hm3 h12 h23 h
  | _ + 128 => omega

def family : Edges State State (Fin 15) :=
  fun i j => (words 15 (edge i j)).image (natToFinset 15)

theorem family_card (i j : State) : (family i j).card = M i j := by
  have hwf : wf 15 (edge i j) = true := safe_wf 15 (edge i j) (clean_edges i j)
  have inj : Set.InjOn (natToFinset 15) (↑(words 15 (edge i j)) : Set ℕ) := by
    intro x hx y hy h
    exact natToFinset_inj (words_lt 15 _ hx) (words_lt 15 _ hy) h
  rw [family, Finset.card_image_iff.mpr inj, card_words 15 _ hwf, sizes_eq i j]

theorem mem_words_M_ne_zero {i a : State} {w : ℕ} (hw : w ∈ words 15 (edge i a)) : M i a ≠ 0 := by
  have hwf : wf 15 (edge i a) = true := safe_wf 15 (edge i a) (clean_edges i a)
  have hpos : 0 < (words 15 (edge i a)).card := Finset.card_pos.mpr ⟨w, hw⟩
  rw [card_words 15 _ hwf, sizes_eq i a] at hpos
  omega

theorem layer_ordered {i j k a b c : State}
    (h12 : eIdx i a ≤ eIdx j b) (h23 : eIdx j b ≤ eIdx k c)
    (hallow : allowed i j k)
    {u v w : ℕ} (hu : u ∈ words 15 (edge i a)) (hv : v ∈ words 15 (edge j b))
    (hw : w ∈ words 15 (edge k c)) (hc : Compat u v w) :
    allowed a b c ∧ (a = b → b = c → i = j ∧ j = k ∧ u = v ∧ v = w) := by
  have hm1 : M i a ≠ 0 := mem_words_M_ne_zero hu
  have hm2 : M j b ≠ 0 := mem_words_M_ne_zero hv
  have hm3 : M k c ≠ 0 := mem_words_M_ne_zero hw
  have hchk := checkOrdered_spec hm1 hm2 hm3 h12 h23
  unfold checkOne at hchk
  have haB : allowedB i j k = true := hallow
  rw [haB] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨habc, hback⟩ | hav
  · refine ⟨habc, fun hab hbc => ?_⟩
    subst hbc hab
    simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, beq_iff_eq, Bool.false_eq_true,
               false_or] at hback
    rcases hback with ⟨hij, hjk⟩
    subst hij hjk
    obtain ⟨rfl, rfl⟩ := safe_sound 15 (edge i a) (clean_edges i a) hu hv hw hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact (avoid_sound 15 _ _ _ hav hu hv hw hc).elim

theorem layer_all : Layer allowed allowed family := by
  intro i j k hallow a b c x hx y hy z hz he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hc : Compat u v w :=
    compat_of_interEq (words_lt 15 _ hu) (words_lt 15 _ hv) (words_lt 15 _ hw) he
  by_cases h12 : eIdx i a ≤ eIdx j b
  · by_cases h23 : eIdx j b ≤ eIdx k c
    · obtain ⟨h1, h2⟩ := layer_ordered h12 h23 hallow hu hv hw hc
      refine ⟨h1, fun hab hbc => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hab hbc
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have h32 : eIdx k c ≤ eIdx j b := Nat.le_of_not_le h23
      by_cases h13 : eIdx i a ≤ eIdx k c
      · obtain ⟨h1, h2⟩ := layer_ordered h13 h32 (allowed_symm_23 _ _ _ hallow) hu hw hv (compat_symm_23 hc)
        refine ⟨allowed_symm_23 _ _ _ h1, fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 (hab.trans hbc) hbc.symm
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h31 : eIdx k c ≤ eIdx i a := Nat.le_of_not_le h13
        obtain ⟨h1, h2⟩ := layer_ordered h31 h12 (allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ hallow)) hw hu hv (compat_symm_12 (compat_symm_23 hc))
        refine ⟨allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ h1), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 (hab.trans hbc).symm hab
        exact ⟨rfl, rfl, rfl, rfl⟩
  · have h21 : eIdx j b ≤ eIdx i a := Nat.le_of_not_le h12
    by_cases h13 : eIdx i a ≤ eIdx k c
    · obtain ⟨h1, h2⟩ := layer_ordered h21 h13 (allowed_symm_12 _ _ _ hallow) hv hu hw (compat_symm_12 hc)
      refine ⟨allowed_symm_12 _ _ _ h1, fun hab hbc => ?_⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hab.symm (hab.trans hbc)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have h31 : eIdx k c ≤ eIdx i a := Nat.le_of_not_le h13
      by_cases h23 : eIdx j b ≤ eIdx k c
      · obtain ⟨h1, h2⟩ := layer_ordered h23 h31 (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ hallow)) hv hw hu (compat_symm_23 (compat_symm_12 hc))
        refine ⟨allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ h1), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hbc (hab.trans hbc).symm
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have h32 : eIdx k c ≤ eIdx j b := Nat.le_of_not_le h23
        obtain ⟨h1, h2⟩ := layer_ordered h32 h21 (allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ hallow))) hw hv hu (compat_symm_13 hc)
        refine ⟨allowed_symm_12 _ _ _ (allowed_symm_23 _ _ _ (allowed_symm_12 _ _ _ h1)), fun hab hbc => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2 hbc.symm hab.symm
        exact ⟨rfl, rfl, rfl, rfl⟩

def firstBit : Edges Unit State Unit :=
  fun _ i => if i.val = 0 then {∅} else if i.val = 1 then {{()}} else ∅

def lastBit : Fam State Unit :=
  fun i => if i.val = 0 then {{()}} else if i.val = 1 then {∅} else ∅

theorem first_ok : Layer (fun (_ _ _ : Unit) => True) allowed firstBit := by
  intro i j k _ a b c x hx y hy z hz h
  have hc' (d : State) (w : Finset Unit) (g : w ∈ firstBit () d) :
      (d = ⟨0, by omega⟩ ∧ w = ∅) ∨ (d = ⟨1, by omega⟩ ∧ w = {()}) := by
    unfold firstBit at g
    split_ifs at g with h0 h1
    · left; exact ⟨Fin.ext h0, Finset.mem_singleton.mp g⟩
    · right; exact ⟨Fin.ext h1, Finset.mem_singleton.mp g⟩
    · exact (Finset.notMem_empty _ g).elim
  rcases hc' a x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' b y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' c z hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [IsInterEq] at h <;> simp <;> unfold allowed allowedB allowedRow sort3 <;> decide +kernel

theorem last_ok : Strong allowed lastBit := by
  intro i j k r x hx y hy z hz h
  have hc' (d : State) (w : Finset Unit) (g : w ∈ lastBit d) :
      (d = ⟨0, by omega⟩ ∧ w = {()}) ∨ (d = ⟨1, by omega⟩ ∧ w = ∅) := by
    unfold lastBit at g
    split_ifs at g with h0 h1
    · left; exact ⟨Fin.ext h0, Finset.mem_singleton.mp g⟩
    · right; exact ⟨Fin.ext h1, Finset.mem_singleton.mp g⟩
    · exact (Finset.notMem_empty _ g).elim
  rcases hc' i x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' j y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc' k z hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [IsInterEq] at h <;> revert r <;> unfold allowed allowedB allowedRow sort3 <;> decide +kernel

theorem walk_count_le (n : ℕ) :
    count M finish n ⟨0, by omega⟩ + count M finish n ⟨1, by omega⟩ ≤
      maxSunflowerFree (15 * n + 2) := by
  obtain ⟨T, t, te, G, ct, g, hc⟩ := walks allowed_diag layer_all last_ok n
  have sf : IsStrongSF (prepend firstBit G ()) := by
    intro x hx y hy z hz he
    exact (prepend_strong first_ok g (i := ()) (j := ()) (k := ()) trivial x hx y hy z hz he).2.2
  have eq : Fintype.card (Unit ⊕ T) = 15 * n + 2 := by
    rw [Fintype.card_sum, ct, Fintype.card_unit, Fintype.card_fin, Nat.mul_comm]
    omega
  have bound := card_le_maxSunflowerFree_of_equiv eq sf
  have hlast : (fun j : State => (lastBit j).card) = finish := by
    funext j
    unfold lastBit finish
    split_ifs <;> simp <;> omega
  have hsz : (fun i j : State => (family i j).card) = M := by
    funext i j; exact family_card i j
  simp only [hsz, hlast] at hc
  rw [prepend_card first_ok g (i := ()) trivial] at bound
  have hsum : ∑ j : State, (firstBit () j).card * (G j).card =
      count M finish n ⟨0, by omega⟩ + count M finish n ⟨1, by omega⟩ := by
    simp [Fin.sum_univ_succ, firstBit, hc]
  rwa [hsum] at bound

theorem perron_step_ok : ∀ i : State, P_num * subEig i ≤ Q_den * ∑ j : State, M i j * subEig j := by
  decide +kernel

theorem count1_eq : ∀ i : State, ∑ j : State, M i j * finish j = c1Vec i := by decide +kernel
theorem count2_eq : ∀ i : State, ∑ j : State, M i j * c1Vec j = c2Vec i := by decide +kernel
theorem count3_eq : ∀ i : State, ∑ j : State, M i j * c2Vec j = c3Vec i := by decide +kernel
theorem cover3_ok : ∀ i : State, subEig i ≤ D_init * c3Vec i := by decide +kernel

theorem init_cover_ok : ∀ i : State, subEig i ≤ D_init * count M finish K0_init i := by
  intro i
  change subEig i ≤ D_init * count M finish 3 i
  have h1 : ∀ x : State, count M finish 1 x = c1Vec x := fun x => by
    rw [count]
    change ∑ j : State, M x j * finish j = c1Vec x
    exact count1_eq x
  have h2 : ∀ x : State, count M finish 2 x = c2Vec x := fun x => by
    rw [count]
    simp only [h1]
    exact count2_eq x
  have h3 : count M finish 3 i = c3Vec i := by
    rw [count]
    simp only [h2]
    exact count3_eq i
  rw [h3]
  exact cover3_ok i

theorem rate_ineq_ok : bound_num ^ 15 * Q_den < P_num * bound_den ^ 15 := by
  decide +kernel

theorem c49a_sunflower_lower_bound :
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  have hQ : 0 < Q_den := by decide +kernel
  have hD : 0 < D_init := by decide +kernel
  have hsub := count_subeig_lower M finish subEig P_num Q_den K0_init D_init hQ hD
    perron_step_ok init_cover_ok
  set ρ : ℝ := (P_num : ℝ) / (Q_den : ℝ)
  set C₁ : ℝ := ((subEig ⟨0, by omega⟩ : ℝ) + (subEig ⟨1, by omega⟩ : ℝ)) / (D_init : ℝ)
  have hρ_gt : 1 < ρ := by
    dsimp [ρ, P_num, Q_den]; norm_num
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁, subEig, D_init]; norm_num
  have hq_pos : 0 < recordBound := by
    unfold recordBound; norm_num
  have hq_lt : recordBound ^ (15 : ℕ) < ρ := by
    dsimp [ρ, recordBound]
    have hden_pos : (0 : ℝ) < (bound_den : ℝ) ^ 15 := by unfold bound_den; positivity
    have hQ_pos : (0 : ℝ) < (Q_den : ℝ) := Nat.cast_pos.mpr hQ
    have hineq : ((bound_num : ℝ) ^ 15) * (Q_den : ℝ) < (P_num : ℝ) * ((bound_den : ℝ) ^ 15) := by
      exact_mod_cast rate_ineq_ok
    have h1 : (bound_num : ℝ) / (bound_den : ℝ) = (1571689854470080128 : ℝ) / (10 ^ 18 : ℝ) := by
      unfold bound_num bound_den; norm_num
    rw [← h1, div_pow, div_lt_div_iff₀ hden_pos hQ_pos]
    exact hineq
  apply stride15_asymptotics (K0 := K0_init) hρ_gt hC₁_pos hq_pos hq_lt
  intro k
  have h0 := hsub k ⟨0, by omega⟩
  have h1 := hsub k ⟨1, by omega⟩
  have hwc : (count M finish (k + K0_init) ⟨0, by omega⟩ : ℝ) +
             (count M finish (k + K0_init) ⟨1, by omega⟩ : ℝ) ≤
             (maxSunflowerFree (15 * (k + K0_init) + 2) : ℝ) := by
    exact_mod_cast walk_count_le (k + K0_init)
  have hC : C₁ * ρ ^ k =
      ρ ^ k * ((subEig ⟨0, by omega⟩ : ℝ) / (D_init : ℝ)) +
      ρ ^ k * ((subEig ⟨1, by omega⟩ : ℝ) / (D_init : ℝ)) := by
    dsimp [C₁]; ring
  linarith

end C49aSunflower.Proof
