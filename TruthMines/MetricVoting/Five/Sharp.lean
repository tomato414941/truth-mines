module

public import TruthMines.MetricVoting.Five.Statement
import TruthMines.MetricVoting.TwoLevel.Sharp

/-! # Exact five-candidate distortion from the small-support certificate -/

@[expose] public section

namespace TruthMines.MetricVoting.Five

/-- Equation (3) is sharp with five candidates, even against all strict metrics. -/
theorem sharp (cert : MixedCheck) (D : ℝ) :
    Attainable D ↔ TwoLevel.Family (1/2) D := by
  sorry

/-- The threshold is unchanged for the weak comparison and pseudometric model. -/
theorem sharp_weak (cert : MixedCheck) (D : ℝ) :
    WeaklyAttainable D ↔ TwoLevel.Family (1/2) D := by
  sorry

theorem enclosure (cert : MixedCheck) :
    ¬ Attainable 2.0632328304 ∧ WeaklyAttainable 2.0632328305 := by
  sorry

end TruthMines.MetricVoting.Five
