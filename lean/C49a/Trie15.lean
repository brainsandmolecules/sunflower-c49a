module

public import C49a.Gluing
import Mathlib.Data.Finset.Image

@[expose] public section

namespace C49aSunflower.Trie15

open C49aSunflower.Gluing

inductive BitTrie : Type
  | empty : BitTrie
  | leaf : BitTrie
  | node (lo hi : BitTrie) : BitTrie
  deriving DecidableEq

def size : BitTrie → ℕ
  | .empty => 0
  | .leaf => 1
  | .node lo hi => size lo + size hi

def words : ℕ → BitTrie → Finset ℕ
  | _, .empty => ∅
  | 0, .leaf => {0}
  | _ + 1, .leaf => ∅
  | 0, .node _ _ => ∅
  | d + 1, .node lo hi =>
      (words d lo).image (fun x => 2 * x) ∪ (words d hi).image (fun x => 2 * x + 1)

def wf : ℕ → BitTrie → Bool
  | _, .empty => true
  | 0, .leaf => true
  | _ + 1, .leaf => false
  | 0, .node _ _ => false
  | d + 1, .node lo hi => wf d lo && wf d hi

def Compat (x y z : ℕ) : Prop :=
  (x &&& y) = (x &&& z) ∧ (x &&& y) = (y &&& z)

theorem compat_symm_12 {x y z : ℕ} (h : Compat x y z) : Compat y x z := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [Nat.and_comm y x, h2, Nat.and_comm y z]
  · rw [Nat.and_comm y x, h1, Nat.and_comm x z]

theorem compat_symm_23 {x y z : ℕ} (h : Compat x y z) : Compat x z y := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · exact h1.symm
  · rw [← h1, h2, Nat.and_comm y z]

theorem compat_symm_13 {x y z : ℕ} (h : Compat x y z) : Compat z y x :=
  compat_symm_12 (compat_symm_23 (compat_symm_12 h))

theorem compat_div2 {x y z : ℕ} (h : Compat x y z) : Compat (x / 2) (y / 2) (z / 2) := by
  rcases h with ⟨h1, h2⟩
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k
  · simp only [Nat.testBit_and, Nat.testBit_div_two]
    have := congrArg (fun n => n.testBit (k + 1)) h1
    simpa [Nat.testBit_and] using this
  · simp only [Nat.testBit_and, Nat.testBit_div_two]
    have := congrArg (fun n => n.testBit (k + 1)) h2
    simpa [Nat.testBit_and] using this

theorem compat_div2_step {u v w bu bv bw : ℕ} (hbu : bu < 2) (hbv : bv < 2) (hbw : bw < 2)
    (h : Compat (2 * u + bu) (2 * v + bv) (2 * w + bw)) : Compat u v w := by
  have hd := compat_div2 h
  rwa [show (2 * u + bu) / 2 = u by omega,
       show (2 * v + bv) / 2 = v by omega,
       show (2 * w + bw) / 2 = w by omega] at hd

theorem compat_not_two_ones_lsb {x y z : ℕ} (h : Compat x y z)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 0) : False := by
  have h1 := congrArg (fun n => n.testBit 0) h.1
  rw [Nat.testBit_and, Nat.testBit_and] at h1
  simp only [Nat.testBit_zero, hx, hy, hz] at h1
  contradiction

def avoid : ℕ → BitTrie → BitTrie → BitTrie → Bool
  | _, .empty, _, _ => true
  | _, _, .empty, _ => true
  | _, _, _, .empty => true
  | 0, .leaf, .leaf, .leaf => false
  | d + 1, .node l1 h1, .node l2 h2, .node l3 h3 =>
      avoid d l1 l2 l3 &&
      avoid d l1 l2 h3 &&
      avoid d l1 h2 l3 &&
      avoid d h1 l2 l3 &&
      avoid d h1 h2 h3
  | _, _, _, _ => true

def safe : ℕ → BitTrie → Bool
  | _, .empty => true
  | 0, .leaf => true
  | d + 1, .node lo hi => safe d lo && safe d hi && avoid d lo lo hi
  | _, _ => false

theorem safe_wf : ∀ (d : ℕ) (t : BitTrie), safe d t = true → wf d t = true
  | d, .empty, _ => by cases d <;> rfl
  | 0, .leaf, _ => rfl
  | _ + 1, .leaf, h => by simp [safe] at h
  | 0, .node _ _, h => by simp [safe] at h
  | d + 1, .node lo hi, h => by
      simp only [safe, Bool.and_eq_true] at h
      simp only [wf, Bool.and_eq_true]
      exact ⟨safe_wf d lo h.1.1, safe_wf d hi h.1.2⟩

theorem words_lt : ∀ (d : ℕ) (t : BitTrie) {x : ℕ}, x ∈ words d t → x < 2 ^ d
  | _, .empty, _, hx => by simp [words] at hx
  | 0, .leaf, x, hx => by simp [words] at hx; subst hx; omega
  | _ + 1, .leaf, _, hx => by simp [words] at hx
  | 0, .node _ _, _, hx => by simp [words] at hx
  | d + 1, .node lo hi, x, hx => by
      simp only [words, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have := words_lt d lo hu; rw [pow_succ']; omega
      · have := words_lt d hi hu; rw [pow_succ']; omega

theorem card_words : ∀ (d : ℕ) (t : BitTrie), wf d t = true → (words d t).card = size t
  | _, .empty, _ => by simp [words, size]
  | 0, .leaf, _ => by simp [words, size]
  | _ + 1, .leaf, h => by simp [wf] at h
  | 0, .node _ _, h => by simp [wf] at h
  | d + 1, .node lo hi, h => by
      simp only [wf, Bool.and_eq_true] at h
      simp only [words, size]
      have hdisj : Disjoint ((words d lo).image (fun x => 2 * x))
                            ((words d hi).image (fun x => 2 * x + 1)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, _, hv⟩
        omega
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b hab => by omega),
          Finset.card_image_of_injective _ (fun a b hab => by omega),
          card_words d lo h.1, card_words d hi h.2]

theorem avoid_sound : ∀ (d : ℕ) (t1 t2 t3 : BitTrie),
    avoid d t1 t2 t3 = true →
    ∀ {x y z : ℕ}, x ∈ words d t1 → y ∈ words d t2 → z ∈ words d t3 → ¬ Compat x y z
  | _, .empty, _, _, _, _, _, _, hx, _, _, _ => by simp [words] at hx
  | _, _, .empty, _, _, _, _, _, _, hy, _, _ => by simp [words] at hy
  | _, _, _, .empty, _, _, _, _, _, _, hz, _ => by simp [words] at hz
  | 0, .leaf, .leaf, .leaf, h, _, _, _, _, _, _, _ => by simp [avoid] at h
  | 0, .node _ _, _, _, _, _, _, _, hx, _, _, _ => by simp [words] at hx
  | 0, _, .node _ _, _, _, _, _, _, _, hy, _, _ => by simp [words] at hy
  | 0, _, _, .node _ _, _, _, _, _, _, _, hz, _ => by simp [words] at hz
  | _ + 1, .leaf, _, _, _, _, _, _, hx, _, _, _ => by simp [words] at hx
  | _ + 1, _, .leaf, _, _, _, _, _, _, hy, _, _ => by simp [words] at hy
  | _ + 1, _, _, .leaf, _, _, _, _, _, _, hz, _ => by simp [words] at hz
  | d + 1, .node l1 h1, .node l2 h2, .node l3 h3, h, x, y, z, hx, hy, hz, hc => by
      simp only [avoid, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨h000, h001⟩, h010⟩, h100⟩, h111⟩
      simp only [words, Finset.mem_union, Finset.mem_image] at hx hy hz
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
        rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
        rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact avoid_sound d l1 l2 l3 h000 hu hv hw (compat_div2_step (bu := 0) (bv := 0) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc))
      · exact avoid_sound d l1 l2 h3 h001 hu hv hw (compat_div2_step (bu := 0) (bv := 0) (bw := 1) (by omega) (by omega) (by omega) (by simpa using hc))
      · exact avoid_sound d l1 h2 l3 h010 hu hv hw (compat_div2_step (bu := 0) (bv := 1) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc))
      · exact compat_not_two_ones_lsb (compat_symm_13 hc) (by omega) (by omega) (by omega)
      · exact avoid_sound d h1 l2 l3 h100 hu hv hw (compat_div2_step (bu := 1) (bv := 0) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc))
      · exact compat_not_two_ones_lsb (compat_symm_23 hc) (by omega) (by omega) (by omega)
      · exact compat_not_two_ones_lsb hc (by omega) (by omega) (by omega)
      · exact avoid_sound d h1 h2 h3 h111 hu hv hw (compat_div2_step (bu := 1) (bv := 1) (bw := 1) (by omega) (by omega) (by omega) (by simpa using hc))

theorem safe_sound : ∀ (d : ℕ) (t : BitTrie),
    safe d t = true →
    ∀ {x y z : ℕ}, x ∈ words d t → y ∈ words d t → z ∈ words d t →
      Compat x y z → x = y ∧ y = z
  | _, .empty, _, _, _, _, hx, _, _, _ => by simp [words] at hx
  | 0, .leaf, _, x, y, z, hx, hy, hz, _ => by
      simp [words] at hx hy hz; subst hx hy hz; exact ⟨rfl, rfl⟩
  | _ + 1, .leaf, h, _, _, _, _, _, _, _ => by simp [safe] at h
  | 0, .node _ _, h, _, _, _, _, _, _, _ => by simp [safe] at h
  | d + 1, .node lo hi, h, x, y, z, hx, hy, hz, hc => by
      simp only [safe, Bool.and_eq_true] at h
      rcases h with ⟨⟨hlo, hhi⟩, hav⟩
      simp only [words, Finset.mem_union, Finset.mem_image] at hx hy hz
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
        rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
        rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨rfl, rfl⟩ := safe_sound d lo hlo hu hv hw (compat_div2_step (bu := 0) (bv := 0) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc))
        exact ⟨rfl, rfl⟩
      · exact (avoid_sound d lo lo hi hav hu hv hw (compat_div2_step (bu := 0) (bv := 0) (bw := 1) (by omega) (by omega) (by omega) (by simpa using hc))).elim
      · exact (avoid_sound d lo lo hi hav hu hw hv (compat_symm_23 (compat_div2_step (bu := 0) (bv := 1) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc)))).elim
      · exact (compat_not_two_ones_lsb (compat_symm_13 hc) (by omega) (by omega) (by omega)).elim
      · exact (avoid_sound d lo lo hi hav hv hw hu (compat_symm_23 (compat_symm_12 (compat_div2_step (bu := 1) (bv := 0) (bw := 0) (by omega) (by omega) (by omega) (by simpa using hc))))).elim
      · exact (compat_not_two_ones_lsb (compat_symm_23 hc) (by omega) (by omega) (by omega)).elim
      · exact (compat_not_two_ones_lsb hc (by omega) (by omega) (by omega)).elim
      · obtain ⟨rfl, rfl⟩ := safe_sound d hi hhi hu hv hw (compat_div2_step (bu := 1) (bv := 1) (bw := 1) (by omega) (by omega) (by omega) (by simpa using hc))
        exact ⟨rfl, rfl⟩

def natToFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

@[simp]
theorem mem_natToFinset {n m : ℕ} {i : Fin n} :
    i ∈ natToFinset n m ↔ m.testBit i.val = true := by
  simp [natToFinset]

theorem natToFinset_inter (n a b : ℕ) :
    natToFinset n (a &&& b) = natToFinset n a ∩ natToFinset n b := by
  ext i
  simp [Nat.testBit_and]

theorem natToFinset_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : natToFinset n a = natToFinset n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [mem_natToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

theorem compat_of_interEq {n a b c : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (_hc : c < 2 ^ n)
    (h : IsInterEq (natToFinset n a) (natToFinset n b) (natToFinset n c)) :
    Compat a b c := by
  obtain ⟨p, q⟩ := h
  rw [← natToFinset_inter, ← natToFinset_inter] at p q
  have hab : a &&& b < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hac : a &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left ha
  have hbc : b &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hb
  exact ⟨natToFinset_inj hab hac p, natToFinset_inj hab hbc q⟩

end C49aSunflower.Trie15
