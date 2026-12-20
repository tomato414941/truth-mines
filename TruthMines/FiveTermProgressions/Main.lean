module

public import TruthMines.SixTermProgressions.Asymptotic

/-!
# Five-term progression-free sets

A lower bound toward [Erdős problem 142](https://www.erdosproblems.com/142).
-/

@[expose] public section

open Filter Finset

namespace TruthMines.FiveTermProgressions

/-- A binary loss coefficient below five at length five. -/
theorem five_term_lower :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 5 → a + i * r ∈ A) → r = 0) ∧
      (N : ℝ) ≤ (A.card : ℝ) *
        (2 : ℝ) ^ ((9999 / 2000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ)) := by
  sorry

end TruthMines.FiveTermProgressions
