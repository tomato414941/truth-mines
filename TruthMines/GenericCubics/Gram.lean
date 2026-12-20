module

public import TruthMines.GenericCubics.Orthogonal

/-! Weighted expansions and comparison with a majorised square sum. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (expand_sq norm_ofReal_of_nonneg complex_cs)
open scoped ComplexConjugate

variable {α β : Type}

lemma weighted_sq (s : Finset α) (t : Finset β) (w : β → ℝ) (g : α → β → ℂ) :
    ((∑ y ∈ t, w y * ‖∑ x ∈ s, g x y‖^2 : ℝ) : ℂ) =
    ∑ x ∈ s, ∑ u ∈ s, ∑ y ∈ t, (w y : ℂ) * (g x y * conj (g u y)) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,expand_sq,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

lemma weighted_gram (s : Finset α) (t : Finset β) (w : β → ℝ) (g : α → β → ℂ)
    (hw : ∀ y, 0 ≤ w y) :
    ∑ y ∈ t, w y * ‖∑ x ∈ s, g x y‖^2 ≤
    ∑ x ∈ s, ∑ u ∈ s, ‖∑ y ∈ t, (w y : ℂ) * (g x y * conj (g u y))‖ := by
  have hp := sum_nonneg (s := t) fun y _ ↦ mul_nonneg (hw y) (sq_nonneg ‖∑ x ∈ s, g x y‖)
  rw [← norm_ofReal_of_nonneg hp,weighted_sq]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)

lemma compare_sq [Fintype β] (s : Finset α) (f : α → ℂ) (i : α → β)
    (hi : Set.InjOn i s) (w : β → ℝ) (hw : ∀ y, 0 ≤ w y) (g : β → ℂ)
    (h : ∀ x ∈ s, ‖f x‖^2 ≤ w (i x) * ‖g (i x)‖^2) :
    ∑ x ∈ s, ‖f x‖^2 ≤ ∑ y, w y * ‖g y‖^2 := by
  calc
    _ ≤ ∑ x ∈ s, w (i x) * ‖g (i x)‖^2 := sum_le_sum h
    _ = ∑ y ∈ s.image i, w y * ‖g y‖^2 := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ mul_nonneg (hw y)
      (sq_nonneg _)

lemma major_cs [Fintype β] (s : Finset α) (i : α → β)
    (hi : Set.InjOn i s) (w : β → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hp : ∀ x ∈ s, 1 ≤ w (i x)) (f : α → ℂ) (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) (g : β → ℂ) :
    ‖∑ x ∈ s, f x * g (i x)‖^2 ≤ (#s:ℝ) * ∑ y, w y * ‖g y‖^2 := by
  apply (complex_cs _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply compare_sq _ _ i hi w hw g
  intro x hx
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (hf _ hx) 2).trans (by rw [one_pow]; exact hp _ hx))
    (sq_nonneg _)

end TruthMines.GenericCubics
