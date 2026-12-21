module

public import TruthMines.ModularCorrelation.Defs

/-!
# Exponential correlation decay for modular functions
-/

@[expose] public section

namespace TruthMines.ModularCorrelation

variable {n m d : ℕ} {K : Type} [Field K] [Fintype K] [NeZero m]

/-- An arbitrary table of a single polynomial cannot predict the residue
with more than exponentially small advantage over a uniform guess. -/
theorem residue_prediction (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d) (g : K → ZMod m) :
    (m : ℝ) * hits P g ≤
      2^n * (1 + decay n m ((Fintype.card K - 1) * d)) := by
  sorry

/-- This includes a nontrivial character of the Hamming residue tested
against the sign of any binary polynomial. -/
theorem modular_correlation (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d)
    (f : K → ℂ) (u : ZMod m → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hu : ∀ a, ‖u a‖ ≤ 1) (hz : ∑ a, u a = 0) :
    ‖phaseSum P f u‖ ≤
      2^n * decay n m ((Fintype.card K - 1) * d) := by
  sorry

end TruthMines.ModularCorrelation
