module

/-
SPDX-License-Identifier: CC-BY-NC-SA-4.0
Adapted from Will Kirschenman's `c49a-sunflower-15bit/Lean/Walk.lean` (commit `44f47593`, CC BY-NC-SA 4.0).
Modified by G. Du, 2026, for Lean 4.36.0; see THIRD_PARTY_NOTICES.md.
-/

public import C49a.Gluing
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace C49aSunflower.Automaton

open C49aSunflower C49aSunflower.Gluing

abbrev Rel3 (Q : Type) := Q → Q → Q → Prop
abbrev Fam (Q A : Type) := Q → Finset (Finset A)
abbrev Edges (P Q B : Type) := P → Fam Q B

section Gluing
variable {P Q A B : Type} [DecidableEq A] [DecidableEq B]

def Strong (R : Rel3 Q) (F : Fam Q A) : Prop :=
  ∀ ⦃i j k⦄, R i j k → ∀ x ∈ F i, ∀ y ∈ F j, ∀ z ∈ F k,
    IsInterEq x y z → i = j ∧ j = k ∧ x = y ∧ y = z

def Layer (R : Rel3 P) (S : Rel3 Q) (E : Edges P Q B) : Prop :=
  ∀ ⦃i j k⦄, R i j k → ∀ a b c, ∀ x ∈ E i a, ∀ y ∈ E j b, ∀ z ∈ E k c,
    IsInterEq x y z → S a b c ∧ (a = b → b = c → i = j ∧ j = k ∧ x = y ∧ y = z)

theorem split_disjSum {x y z : Finset B} {u v w : Finset A}
    (h : IsInterEq (x.disjSum u) (y.disjSum v) (z.disjSum w)) :
    IsInterEq x y z ∧ IsInterEq u v w := by
  have decomp (d e : Finset B) (p q : Finset A) :
      d.disjSum p ∩ e.disjSum q = (d ∩ e).disjSum (p ∩ q) := by
    ext a
    cases a <;> simp
  unfold IsInterEq at *
  simp only [decomp, Finset.disjSum_inj] at h
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

variable [Fintype Q]

def choices (E : Edges P Q B) (F : Fam Q A) (i : P) :
    Finset (Σ _ : Q, Finset B × Finset A) :=
  Finset.univ.sigma fun j => E i j ×ˢ F j

def emit (p : Σ _ : Q, Finset B × Finset A) : Finset (B ⊕ A) :=
  p.2.1.disjSum p.2.2

def prepend (E : Edges P Q B) (F : Fam Q A) : Fam P (B ⊕ A) :=
  fun i => (choices E F i).image emit

theorem recover {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) {i j k} (r : R i j k)
    {p q t} (hp : p ∈ choices E F i) (hq : q ∈ choices E F j) (ht : t ∈ choices E F k)
    (h : IsInterEq (emit p) (emit q) (emit t)) :
    i = j ∧ j = k ∧ p = q ∧ q = t := by
  rcases p with ⟨a, x, u⟩
  rcases q with ⟨b, y, v⟩
  rcases t with ⟨c, z, w⟩
  simp only [choices, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product] at hp hq ht
  obtain ⟨h1, h2⟩ := split_disjSum h
  obtain ⟨s, eq⟩ := hE r a b c x hp.1 y hq.1 z ht.1 h1
  obtain ⟨e, f, g, l⟩ := hF s u hp.2 v hq.2 w ht.2 h2
  obtain ⟨m, n, o, p⟩ := eq e f
  subst b c y z v w
  exact ⟨m, n, rfl, rfl⟩

theorem prepend_strong {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) : Strong R (prepend E F) := by
  intro i j k r x hx y hy z hz h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a, b, c, d⟩ := recover hE hF r hp hq ht h
  exact ⟨a, b, congrArg emit c, congrArg emit d⟩

theorem prepend_card {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) {i} (r : R i i i) :
    (prepend E F i).card = ∑ j, (E i j).card * (F j).card := by
  have inj : Set.InjOn emit (↑(choices E F i) : Set (Σ _ : Q, Finset B × Finset A)) := by
    intro p hp q hq he
    have h : IsInterEq (emit p) (emit q) (emit q) := by rw [he]; exact ⟨rfl, rfl⟩
    exact (recover hE hF r hp hq hq h).2.2.1
  rw [prepend, Finset.card_image_iff.mpr inj, choices, Finset.card_sigma]
  simp only [Finset.card_product]

def count (M : Q → Q → ℕ) (last : Q → ℕ) : ℕ → Q → ℕ
  | 0 => last
  | k + 1 => fun i => ∑ j, M i j * count M last k j

theorem walks {R : Rel3 Q} {E : Edges Q Q B} {F : Fam Q A}
    [Fintype B] [Fintype A] (diag : ∀ i, R i i i) (hE : Layer R R E) (hF : Strong R F)
    (k : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (G : Fam Q T),
      Fintype.card T = k * Fintype.card B + Fintype.card A ∧ Strong R G ∧
      ∀ i, (G i).card = count (fun i j => (E i j).card) (fun j => (F j).card) k i := by
  induction k with
  | zero => exact ⟨A, inferInstance, inferInstance, F, by simp, hF, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨T, t, te, G, hT, hG, hc⟩ := ih
    refine ⟨B ⊕ T, inferInstance, inferInstance, prepend E G, ?_, prepend_strong hE hG, ?_⟩
    · rw [Fintype.card_sum, hT, Nat.succ_mul]; omega
    · intro i
      rw [prepend_card hE hG (diag i), count]
      simp only [hc]

end Gluing

section Growth

theorem count_subeig_lower {S : ℕ} (M : Fin S → Fin S → ℕ) (last v : Fin S → ℕ)
    (P Q K0 D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (hstep : ∀ i : Fin S, P * v i ≤ Q * ∑ j : Fin S, M i j * v j)
    (hinit : ∀ i : Fin S, v i ≤ D * count M last K0 i) :
    ∀ k : ℕ, ∀ i : Fin S,
      ((P : ℝ) / (Q : ℝ)) ^ k * ((v i : ℝ) / (D : ℝ)) ≤ (count M last (k + K0) i : ℝ) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  intro k
  induction k with
  | zero =>
    intro i
    simp only [pow_zero, one_mul, zero_add]
    rw [div_le_iff₀ hDr]
    have h0 : (v i : ℝ) ≤ (D : ℝ) * (count M last K0 i : ℝ) := by exact_mod_cast hinit i
    linarith
  | succ k ih =>
    intro i
    have hstep_r : (P : ℝ) * (v i : ℝ) ≤ (Q : ℝ) * ∑ j : Fin S, (M i j : ℝ) * (v j : ℝ) := by
      exact_mod_cast hstep i
    have hdiv : ((P : ℝ) / (Q : ℝ)) * (v i : ℝ) ≤ ∑ j : Fin S, (M i j : ℝ) * (v j : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hQr]
      linarith
    have hsum :
        ((P : ℝ) / (Q : ℝ)) ^ k * (∑ j : Fin S, (M i j : ℝ) * ((v j : ℝ) / (D : ℝ))) ≤
        ∑ j : Fin S, (M i j : ℝ) * (count M last (k + K0) j : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hM : (0 : ℝ) ≤ (M i j : ℝ) := Nat.cast_nonneg _
      have hij := ih j
      calc ((P : ℝ) / (Q : ℝ)) ^ k * ((M i j : ℝ) * ((v j : ℝ) / (D : ℝ)))
          = (M i j : ℝ) * (((P : ℝ) / (Q : ℝ)) ^ k * ((v j : ℝ) / (D : ℝ))) := by ring
        _ ≤ (M i j : ℝ) * (count M last (k + K0) j : ℝ) := by gcongr
    have hcount_eq : (count M last (k + 1 + K0) i : ℝ) =
        ∑ j : Fin S, (M i j : ℝ) * (count M last (k + K0) j : ℝ) := by
      rw [show k + 1 + K0 = (k + K0) + 1 by omega, count]
      push_cast
      rfl
    rw [hcount_eq]
    have hPnonneg : (0 : ℝ) ≤ ((P : ℝ) / (Q : ℝ)) ^ k := pow_nonneg (div_nonneg (Nat.cast_nonneg _) hQr.le) k
    calc ((P : ℝ) / (Q : ℝ)) ^ (k + 1) * ((v i : ℝ) / (D : ℝ))
        = ((P : ℝ) / (Q : ℝ)) ^ k * (((P : ℝ) / (Q : ℝ)) * (v i : ℝ) / (D : ℝ)) := by
            rw [pow_succ]; ring
      _ ≤ ((P : ℝ) / (Q : ℝ)) ^ k * ((∑ j : Fin S, (M i j : ℝ) * (v j : ℝ)) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hDr.le) hPnonneg
      _ = ((P : ℝ) / (Q : ℝ)) ^ k * (∑ j : Fin S, (M i j : ℝ) * ((v j : ℝ) / (D : ℝ))) := by
            congr 1
            simp only [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _; ring
      _ ≤ ∑ j : Fin S, (M i j : ℝ) * (count M last (k + K0) j : ℝ) := hsum

theorem stride15_asymptotics {ρ C₁ q : ℝ} {K0 : ℕ}
    (hρ : 1 < ρ) (hC₁ : 0 < C₁) (hq_pos : 0 < q) (hq_lt : q ^ (15 : ℕ) < ρ)
    (hchain : ∀ k : ℕ, C₁ * ρ ^ k ≤ (maxSunflowerFree (15 * (k + K0) + 2) : ℝ)) :
    q < sunflowerCapacity ∧ ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) := by
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  set r : ℝ := ρ ^ ((15 : ℝ)⁻¹)
  have hr_gt_one : 1 < r := by
    dsimp [r]
    exact Real.one_lt_rpow hρ (by norm_num)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hr15 : r ^ (15 : ℕ) = ρ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  have hq_lt_r : q < r := by
    by_contra h
    push Not at h
    have hpow : r ^ (15 : ℕ) ≤ q ^ (15 : ℕ) := pow_le_pow_left₀ hr_pos.le h 15
    rw [hr15] at hpow
    linarith
  set N0 : ℕ := 15 * K0 + 2
  set C2 : ℝ := C₁ / r ^ (15 * K0 + 17)
  have hC2 : 0 < C2 := div_pos hC₁ (pow_pos hr_pos _)
  have hall : ∀ n : ℕ, N0 ≤ n → C2 * r ^ n ≤ (maxSunflowerFree n : ℝ) := by
    intro n hn
    set m : ℕ := (n - 2) / 15
    have hm_ge : K0 ≤ m := by omega
    set k : ℕ := m - K0
    have hkm : k + K0 = m := by omega
    have hle_n : 15 * (k + K0) + 2 ≤ n := by omega
    have hn_le : n ≤ 15 * k + (15 * K0 + 17) := by omega
    have hmono : (maxSunflowerFree (15 * (k + K0) + 2) : ℝ) ≤ (maxSunflowerFree n : ℝ) := by
      exact_mod_cast maxSunflowerFree_mono hle_n
    have hpow_le : r ^ n ≤ r ^ (15 * k + (15 * K0 + 17)) :=
      pow_le_pow_right₀ hr_gt_one.le hn_le
    have hpow_eq : r ^ (15 * k + (15 * K0 + 17)) = ρ ^ k * r ^ (15 * K0 + 17) := by
      rw [pow_add, pow_mul, hr15]
    have hden_pos : 0 < r ^ (15 * K0 + 17) := pow_pos hr_pos _
    calc C2 * r ^ n
        ≤ C2 * (ρ ^ k * r ^ (15 * K0 + 17)) := by gcongr; rw [← hpow_eq]; exact hpow_le
      _ = C₁ * ρ ^ k := by dsimp [C2]; field_simp [hden_pos.ne']
      _ ≤ (maxSunflowerFree (15 * (k + K0) + 2) : ℝ) := hchain k
      _ ≤ (maxSunflowerFree n : ℝ) := hmono
  have hqr_lt1 : q / r < 1 := (div_lt_one hr_pos).mpr hq_lt_r
  have hqr_nn : 0 ≤ q / r := div_nonneg hq_pos.le hr_pos.le
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hC2 hqr_lt1
  have heventual : ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N0 (max N1 1), ?_⟩
    intro n hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hpow_n : (q / r) ^ n < C2 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one hqr_nn hqr_lt1.le hn1) hN1
    have hr_pow_pos : 0 < r ^ n := pow_pos hr_pos n
    have h1 : q ^ n < C2 * r ^ n := by
      rw [div_pow, div_lt_iff₀ hr_pow_pos] at hpow_n
      exact hpow_n
    exact lt_of_lt_of_le h1 (hall n hn0)
  have hmid_gt : q < (q + r) / 2 := by linarith
  have hmid_lt : (q + r) / 2 < r := by linarith
  set qm : ℝ := (q + r) / 2
  have hqm_pos : 0 < qm := by linarith
  have hqmr_lt1 : qm / r < 1 := (div_lt_one hr_pos).mpr hmid_lt
  have hqmr_nn : 0 ≤ qm / r := div_nonneg hqm_pos.le hr_pos.le
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hC2 hqmr_lt1
  have hlim_ge : qm ≤ sunflowerCapacity := by
    unfold sunflowerCapacity
    apply Filter.le_limsup_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro a
      refine ⟨max a (max N0 (max N2 1)), le_max_left _ _, ?_⟩
      set n := max a (max N0 (max N2 1))
      have hn0 : N0 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
      have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      have hpow_n : (qm / r) ^ n < C2 :=
        lt_of_le_of_lt (pow_le_pow_of_le_one hqmr_nn hqmr_lt1.le hn2) hN2
      have hr_pow_pos : 0 < r ^ n := pow_pos hr_pos n
      have h1 : qm ^ n ≤ (maxSunflowerFree n : ℝ) := by
        rw [div_pow, div_lt_iff₀ hr_pow_pos] at hpow_n
        exact le_trans hpow_n.le (hall n hn0)
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_r.le
      have hstep := Real.rpow_le_rpow (pow_nonneg hqm_pos.le n) h1 hinv
      have hleft : (qm ^ n) ^ ((n : ℝ)⁻¹) = qm := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hqm_pos.le, mul_inv_cancel₀ hn_r.ne', Real.rpow_one]
      rwa [hleft] at hstep
    · refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hle : maxSunflowerFree n ≤ 2 ^ n := by
        unfold maxSunflowerFree
        apply csSup_le
        · exact ⟨0, ∅, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        · rintro k ⟨F, _, rfl⟩
          calc F.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ F
            _ = 2 ^ n := by simp
      have hle_r : (maxSunflowerFree n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (inv_nonneg.mpr hn_r.le)
      have h2 : ((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = (2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_inv_cancel₀ hn_r.ne', Real.rpow_one]
      rwa [h2] at h1
  exact ⟨lt_of_lt_of_le hmid_gt hlim_ge, heventual⟩

end Growth
end C49aSunflower.Automaton
