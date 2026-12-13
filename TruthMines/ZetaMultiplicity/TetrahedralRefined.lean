module

public import TruthMines.ZetaMultiplicity.RefinedDensity
import Mathlib.Tactic.FieldSimp

/-!
# Refined bounds for tetrahedral fixed fields

For q congruent to one modulo twelve, the full threshold is now the
quotient of q−1 by twelve. Half that threshold retains all but 14/q
of the mass.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd.Tetrahedral

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    {H : Subgroup PSL(2,F)} (h : Tetrahedral H)
    (hq : Fintype.card F % 12 = 1) (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hq hρ

theorem refined :
    ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ H) (Fintype.card F / 12)) atTop := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 12 - 1
  have hn : n + 1 = Fintype.card F / 12 := by dsimp [n]; omega
  have hd : 2 * Nat.card (T F) - Nat.card H * n = 12 := by rw [h.card]; omega
  have hb : 7 * (2 * Nat.card (T F)) - Nat.card H * n = 6 * Fintype.card F + 6 := by
    rw [h.card]; omega
  have hh := h.pieces.refined (by decide) (by omega) (n := n) (by omega) ρ hρ
  dsimp only at hh
  rw [hn, hd, hb] at hh
  refine le_trans (le_of_eq ?_) hh
  push_cast
  have hp' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

theorem refined_near_one :
    1 - 14 / (Fintype.card F : ℝ) ≤
      liminf (proportion (subfield ρ H) (Fintype.card F / 24 + 1)) atTop := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 24
  have hl : Nat.card H * n < 2 * Nat.card (T F) := by rw [h.card]; dsimp [n]; omega
  refine le_trans ?_ (h.pieces.refined (by decide) (by omega) hl ρ hρ)
  apply sub_le_sub_left
  have hp' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < (↑(2 * Nat.card (T F) - Nat.card H * n) : ℝ) :=
    by exact_mod_cast Nat.sub_pos_of_lt hl
  rw [div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr ?_) hp'.le
  exact_mod_cast (show 7 * (2 * Nat.card (T F)) - Nat.card H * n +
    (2 * Nat.card (T F) - Nat.card H * n) ≤ 14 * (2 * Nat.card (T F) - Nat.card H * n) by
      rw [h.card]; dsimp [n]; omega)

end TruthMines.ZetaMultiplicity.Odd.Tetrahedral
