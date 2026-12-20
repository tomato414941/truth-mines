module

public import TruthMines.MetricVoting.Four.Statement

/-! # Exact four-candidate distortion and a numerical enclosure -/

@[expose] public section

namespace TruthMines.MetricVoting.Four

/-- The four-candidate extremal family suffices for arbitrary finite electorates. -/
theorem sharp (D : ℝ) : Attainable D ↔ FamilyBound D := by
  sorry

/-- The same threshold holds for weakly consistent pseudometrics. -/
theorem sharp_weak (D : ℝ) : WeaklyAttainable D ↔ FamilyBound D := by
  sorry

/-- A numerical enclosure of the optimal guarantee. -/
theorem enclosure : ¬ Attainable 2.0495737 ∧ WeaklyAttainable 2.049574 := by
  sorry

end TruthMines.MetricVoting.Four
