module

public import TruthMines.ZetaMultiplicity.InvolutionModel
public import TruthMines.ZetaMultiplicity.EvenOrders
public import TruthMines.ZetaMultiplicity.RankTwo
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound for the proportion of distinct zeros in even characteristic

For a faithful action of SL₂(q), q even, the leading coefficient of
the majorant over the fixed field is q². This is the sum of the
irreducible degrees. In particular every subgroup of order less than
q gives a fixed field with a positive proportion of multiple zeros.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [CharP F 2] in
private theorem normalized (n : ℕ) :
    (n : ℝ) * ((1 - 1 / (Nat.card (Odd.translations F) : ℝ)) / Nat.card (torus F)) +
      1 / Nat.card SL(2,F) =
      (n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F) := by
  rw [card_torus, Odd.card_translations, card_field F]
  have hu : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  ring

include hρ

theorem distinct_upper :
    limsup (distinctProportion M) atTop ≤
      (Fintype.card F : ℝ)^2 / Nat.card SL(2,F) := by
  refine (involutions.distinct frobenius ρ hρ).trans (le_of_eq ?_)
  have he := normalized (F := F) 1
  rw [Nat.cast_one, one_mul] at he
  rw [he, card_SL₂, ← Fintype.card_units, card_field F]
  have hu : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  ring

theorem fixed_certificate (H : Subgroup SL(2,F)) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) ≤
      certifiedDensity (subfield ρ H) (n+1) := by
  rw [← normalized]
  exact involutions.fixed_loss frobenius ρ hρ H n

theorem fixed_density (H : Subgroup SL(2,F)) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop :=
  (fixed_certificate ρ hρ H n).trans (certified_le _ _)

theorem multiple_density (H : Subgroup SL(2,F)) :
    1 - Nat.card H * ((Fintype.card F : ℝ)^2 / Nat.card SL(2,F)) ≤
      liminf (proportion (subfield ρ H) 2) atTop := by
  refine le_trans (le_of_eq ?_) (fixed_density ρ hρ H 1)
  rw [card_SL₂, ← Fintype.card_units, card_field F]
  have hu : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Split
