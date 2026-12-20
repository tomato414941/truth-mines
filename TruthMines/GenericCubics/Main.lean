module

public import TruthMines.GenericCubics.Problem

/-! An upper bound for the variable count in Green’s Problem 99(ii). -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (interval UniformAP)

theorem generic_nonempty : ∃ Q : Form, Q.Generic := by
  sorry

/-- Progression discrepancy suffices for a generic cubic in 28 variables. -/
theorem twenty_eight_variables (Q : Form) (hQ : Q.Generic) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : ℕ, 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X)^28 * reps Q (interval X) n| ≤
          ε * (X:ℝ)^25 := by
  sorry

end TruthMines.GenericCubics
