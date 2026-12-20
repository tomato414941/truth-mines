module

public import TruthMines.FourSquares.Problem

/-! A counterexample for Green's Problem 99(iii). -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

/-- Polynomial Fourier uniformity alone does not give the expected four-square count.
Both the level and the number of representations have order X². The partition into
two halves puts every representation in one half and none in the other. -/
theorem four_squares (d L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X M : ℕ, L < X ∧ X ^ 2 ≤ 4 * M ∧ M ≤ X ^ 2 ∧
      X ^ 2 ≤ reps (interval X) M ∧ reps (interval X) M < 4 * X ^ 2 ∧
      ∃ A ⊆ interval X, 2 * #A = X ∧
        cubes X (d + 1) (colour A X) ≤ ε * (X : ℝ) ^ (d + 2) ∧
        SmallBias A X d ε ∧ SmallBias (interval X \ A) X d ε ∧
        reps A M = 0 ∧ reps (interval X \ A) M = reps (interval X) M := by
  sorry

end TruthMines.FourSquares
