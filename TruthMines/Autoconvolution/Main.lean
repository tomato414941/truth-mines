module

public import TruthMines.Autoconvolution.Problem

/-!
# Symmetry breaking in the minimum autoconvolution problem
-/

@[expose] public section

open MeasureTheory

namespace TruthMines.Autoconvolution

/-- For every real p > 2, a single probability density strictly beats
the entire symmetric class by a positive gap in p-th power energy.
The restriction to finite energy excludes only infinite competitors. -/
theorem symmetry_breaking (p : ℝ) (hp : 2 < p) :
    ∃ (f : ℝ → ℝ) (gap : ℝ), Density f ∧ Integrable (fun x => selfConv f x ^ p) ∧
      0 < gap ∧ ∀ g : ℝ → ℝ, Density g → (∀ᵐ x, g (-x) = g x) →
        Integrable (fun x => selfConv g x ^ p) → energy p f + gap ≤ energy p g := by
  sorry

end TruthMines.Autoconvolution
