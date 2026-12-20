module

public import TruthMines.RandomTranslateCoverage.Profile
public import TruthMines.RandomTranslateCoverage.PrivateCount
public import TruthMines.RandomTranslateCoverage.RareRows

/-!
# Sharp coverage by translates of a random set

The only unfinished proof is the simultaneous estimate for independent rows.
-/

@[expose] public section

namespace RandomTranslateCoverage

/-- Outstanding joint probability bound in the independent model. -/
theorem simultaneous_block_probability : SimultaneousBlockProbability := by
  sorry

/-- Simultaneous sharp coverage up to a growing budget, including sources
below square-root size. All logarithms are natural. -/
theorem sharp_random_translate_coverage :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, ∀ [NeZero N], k ^ 2 ≤ N →
      ∀ C : ℝ, 1 ≤ C →
      let h := Real.log (Real.log k)
      N * Real.exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * Real.log k →
      1 - 1 / h ≤ profileProbability N k C (1 / h) := by
  exact profile_probability_of_block_probability simultaneous_block_probability

end RandomTranslateCoverage
