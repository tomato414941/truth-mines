module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Large sets of integers without six-term arithmetic progressions

Lower bound towards [Erdős problem 142](https://www.erdosproblems.com/142).
-/

@[expose] public section

open Filter Finset

namespace TruthMines.SixTermProgressions

/-- A six-term construction with binary loss coefficient strictly below five. -/
theorem six_term_lower :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 6 → a + i * r ∈ A) → r = 0) ∧
      (N : ℝ) ≤ (A.card : ℝ) *
        (2 : ℝ) ^ ((4999 / 1000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ)) := by
  sorry

end TruthMines.SixTermProgressions
