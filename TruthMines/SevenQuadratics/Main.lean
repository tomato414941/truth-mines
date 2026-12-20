import TruthMines.SevenQuadratics.Problem

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.SevenQuadratics

theorem generic_nonempty : ∃ Q : Form, Q.Generic := by
  sorry

/-- Power saving at the critical exponent, uniform in all seven input functions. -/
theorem complete_power_saving (Q : Form) (hQ : Q.Generic) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (f : I → ZMod q → ℂ) (g h : ZMod q → ℂ),
    (∀ i x, ‖f i x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
    (q : ℝ) ^ η * ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit,
      ‖complete Q f g h r‖ ≤ C * (q : ℝ) ^ 6 := by
  sorry

/-- Green's Problem 99(i). Progression discrepancy suffices, uniformly in the level. -/
theorem seven_variables (Q : Form) (hQ : Q.Generic) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℕ), 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X) ^ 7 * reps Q (interval X) n| ≤
          ε * (X : ℝ) ^ 5 := by
  sorry

end TruthMines.SevenQuadratics
