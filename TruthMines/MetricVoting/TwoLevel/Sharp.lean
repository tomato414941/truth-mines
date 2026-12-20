module

public import TruthMines.MetricVoting.TwoLevel.Statement

/-! # Exact finite and unrestricted-count thresholds for two-level biases -/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

/-- Equation (3) gives the optimal factor for each candidate count at least four. -/
theorem sharp {k : ℕ} (hk : 0 < k) (D : ℝ) :
    Strict k D ↔ Family (1 / (k : ℝ)) D := by
  sorry

/-- Allowing weak comparisons, coincident candidates and arbitrary voter locations
at the same two radial levels does not change this threshold. -/
theorem sharp_weak {k : ℕ} (hk : 0 < k) (D : ℝ) :
    Weak k D ↔ Family (1 / (k : ℝ)) D := by
  sorry

/-- The limiting family characterizes simultaneous attainability at all counts. -/
theorem uniform (D : ℝ) :
    (∀ k : ℕ, 0 < k → Strict k D) ↔ Family 0 D := by
  sorry

theorem uniform_weak (D : ℝ) :
    (∀ k : ℕ, 0 < k → Weak k D) ↔ Family 0 D := by
  sorry

theorem enclosure :
    (¬ ∀ k : ℕ, 0 < k → Strict k 2.11263537) ∧
      (∀ k : ℕ, 0 < k → Weak k 2.11263538) := by
  sorry

end TruthMines.MetricVoting.TwoLevel
