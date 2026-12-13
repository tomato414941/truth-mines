module

public import TruthMines.ZetaMultiplicity.EvenDegrees

/-!
# The irreducible degree sum and distinct zeros

The relative multiplicity from the translation subgroup, augmented by
the trivial representation, counts every complex irreducible once.
Its degree controls the upper proportion of distinct zeros.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem degree_identity (i : Irr ℂ SL(2,F)) :
    i.rep.dim + Fintype.card Fˣ * (cosetRep (⊤ : Subgroup SL(2,F))).mult i =
      Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  have hp := (dim_pos_iff i.rep).mpr i.irred.nontrivial
  by_cases ht : 0 < (cosetRep (⊤ : Subgroup SL(2,F))).mult i
  · have hd : i.rep.dim ≤ 1 := by
      simpa only [cosetRep, dim_perm, Subgroup.index_top] using
        (i.irred.dim_le_of_pair_pos (B := cosetRep (⊤ : Subgroup SL(2,F))) ht)
    have h₁ := coset_antitone (show Odd.translations F ≤ ⊤ from le_top) i
    have h₂ := coset_antitone (show ⊥ ≤ Odd.translations F from bot_le) i
    rw [regular_mult] at h₂
    rw [show (cosetRep (⊤ : Subgroup SL(2,F))).mult i = 1 by omega, mul_one]
    omega
  · rw [Nat.eq_zero_of_not_pos ht, mul_zero, add_zero]
    exact (degree_model i).resolve_left (by omega)

variable [Fintype (Irr ℂ SL(2,F))]

theorem sum_degrees :
    ∑ i : Irr ℂ SL(2,F), i.rep.dim = Fintype.card F ^ 2 := by
  let t := Fintype.card Fˣ
  let U := Odd.translations F
  have hc : U.index = t * (Fintype.card F+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
    rw [U.card_mul_index, card_SL₂, show Nat.card U = _ from Odd.card_translations F,
      ← Fintype.card_units, mul_assoc]
  have hs : ∀ H : Subgroup SL(2,F),
      (∑ i : Irr ℂ SL(2,F), (cosetRep H).mult i * i.rep.dim) = H.index := by
    intro H
    rw [← dim_decomp _ _ (Finset.subset_univ _),cosetRep,dim_perm]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Irr ℂ SL(2,F)) _ =>
    congrArg (· * i.rep.dim) (degree_identity i))
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have hr := hs ⊥
  simp only [regular_mult, Subgroup.index_bot] at hr
  rw [hr,hs,hs,Subgroup.index_top, mul_one, card_SL₂, ← Fintype.card_units, hc] at he
  rw [card_field F] at he ⊢
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Fˣ))
  apply Nat.add_right_cancel (m := t * (Fintype.card Fˣ + 1 + 1))
  rw [← he]
  unfold t
  ring

theorem distinct_by_degrees {M : Type} [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    limsup (distinctProportion M) atTop ≤
      ((∑ i : Irr ℂ SL(2,F), i.rep.dim : ℕ) : ℝ) / Nat.card SL(2,F) := by
  rw [sum_degrees,Nat.cast_pow]
  exact distinct_upper ρ hρ

end TruthMines.ZetaMultiplicity.Split
