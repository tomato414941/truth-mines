import TruthMines.SevenQuadratics.Power
import TruthMines.SevenQuadratics.Witness

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.SevenQuadratics

/-- Green's Problem 99(i). Progression discrepancy suffices, uniformly in the level. -/
theorem seven_variables (Q : Form) (hQ : Q.Generic) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℕ), 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X) ^ 7 * reps Q (interval X) n| ≤
          ε * (X : ℝ) ^ 5 := by
  sorry

end TruthMines.SevenQuadratics
