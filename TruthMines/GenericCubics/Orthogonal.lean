module

public import TruthMines.GenericCubics.Projection

/-! Orthogonality on products of cyclic groups, including the size bound for two annihilating sets. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open ZMod
open SevenQuadratics (ortho char_sub expand_sq)
open scoped ComplexConjugate

variable {α : Type} {q : ℕ} [NeZero q]

lemma char_sum (s : Finset α) (f : α → ZMod q) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

variable [Fintype α] [DecidableEq α]

lemma vector_ortho (v : ModVec α q) :
    ∑ u : ModVec α q, stdAddChar (u ⬝ᵥ v) =
      if v = 0 then (q : ℂ)^Fintype.card α else 0 := by
  simp only [dotProduct,char_sum]
  rw [← Fintype.prod_sum (fun i (r : ZMod q) ↦ stdAddChar (r*v i))]
  simp_rw [ortho]
  split
  next h => simp [h]
  next h =>
    have : ∃ i, v i ≠ 0 := by
      by_contra! hz
      exact h (funext hz)
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma vector_parseval (t : Finset (ModVec α q)) :
    ∑ u : ModVec α q, ‖∑ v ∈ t, stdAddChar (u ⬝ᵥ v)‖^2 =
      (#t : ℝ) * (q:ℝ)^Fintype.card α := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [Complex.ofReal_sum,expand_sq,Complex.ofReal_natCast,
    ← char_sub,← dotProduct_sub]
  rw [sum_comm]
  calc
    _ = ∑ _v ∈ t, (q:ℂ)^Fintype.card α := by
      apply sum_congr rfl
      intro v hv
      rw [sum_comm]
      simp_rw [vector_ortho,sub_eq_zero]
      simp [hv]
    _ = _ := by simp

lemma orthogonal_card (s t : Finset (ModVec α q))
    (h : ∀ u ∈ s, ∀ v ∈ t, u ⬝ᵥ v = 0) : #s * #t ≤ q^Fintype.card α := by
  by_cases ht : #t = 0
  · simp [ht]
  have hp : (0:ℝ) < #t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hh : (#s:ℝ) * #t * #t ≤ (q:ℝ)^Fintype.card α * #t := by
    calc
      _ = ∑ _u ∈ s, (#t:ℝ)^2 := by simp [sq,mul_assoc]
      _ = ∑ u ∈ s, ‖∑ v ∈ t, stdAddChar (u ⬝ᵥ v)‖^2 := by
        apply sum_congr rfl
        intro u hu
        rw [sum_congr rfl (fun v hv ↦ congrArg stdAddChar (h u hu v hv))]
        simp
      _ ≤ ∑ u, ‖∑ v ∈ t, stdAddChar (u ⬝ᵥ v)‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      _ = _ := by rw [vector_parseval,mul_comm]
  exact_mod_cast le_of_mul_le_mul_right hh hp

end TruthMines.GenericCubics
