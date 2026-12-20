module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

/-! # Target for Erdős problem 160 -/

@[expose] public section

namespace TruthMines.ProgressionColors

open Filter Real

/-- An upper bound for the minimum number of colors forcing three distinct
colors on every proper four-term arithmetic progression in [1,N]. -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
      (K : ℝ) ≤ exp (C * log (N:ℝ) ^ (32/43:ℝ) * log (log (N:ℝ)) ^ 2) ∧
      ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card := by
  sorry

end TruthMines.ProgressionColors
