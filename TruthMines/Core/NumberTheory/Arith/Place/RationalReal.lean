module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-! # The archimedean place of the rational field -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

/-- The unique rational infinite place, with the normalized absolute value. -/
def realPlace : Place ℚ := .inf Rat.infinitePlace

theorem real_abv (x : ℚ) : realPlace.abv x = ‖algebraMap ℚ ℝ x‖ := by
  change Rat.infinitePlace x = _
  rw [Rat.infinitePlace_apply, eq_ratCast, Real.norm_eq_abs, Rat.cast_abs]

theorem at_real (u : ℤ) : realPlace.abv (u : ℚ) = ‖u‖ := by
  rw [real_abv, map_intCast, Int.norm_cast_real]

theorem real_nat (a : ℕ) : realPlace.abv a = a := by
  rw [real_abv, map_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _)]

end TruthMines.Core.NumberTheory.Arith
