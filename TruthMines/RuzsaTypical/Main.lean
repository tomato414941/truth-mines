module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Large solution-free sets for typical genus-one equations

Fix the common sum `s` of the two pairs of coefficients. For all but a proportion
`O((log s)^(-η))` of the ordered pairs `0 < a,c < s`, for some absolute `η > 0`,
the equation `a x + (s-a) y = c z + (s-c) w` has solution-free exponent strictly
greater than two thirds. The size threshold and the excess over two thirds may
depend on the coefficients.
-/

open Filter Finset
open scoped Classical

@[expose] public section

namespace TruthMines.RuzsaTypical

/-- Only constant quadruples can solve the equation, including when some of
the entries repeat. -/
def BeatsTwoThirds (s a c : ℕ) : Prop :=
  ∃ δ : ℝ, 2 / 3 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (N : ℝ) ^ δ ≤ A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        a * x + (s - a) * y = c * z + (s - c) * w → x = y ∧ y = z ∧ z = w

/-- Count all exceptions at common sum `s`, even the symmetric forms. -/
noncomputable def exceptional (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 s) ×ˢ (Ioo 0 s)).filter fun v ↦ ¬ BeatsTwoThirds s v.1 v.2

/-- A power of a logarithm saving for the exceptional pairs at every large sum. -/
theorem typical_beats_two_thirds :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s : ℕ in atTop,
      ((exceptional s).card : ℝ) * (Real.log s) ^ η ≤ (s : ℝ) ^ 2 := by
  sorry

end TruthMines.RuzsaTypical
