module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.Geometry.Hodge.CovectorWedge

/-!
# The exterior product of smooth differential forms

The existing Mathlib-based covector wedge acts pointwise on the genuine
tangent-space forms. Naturality under linear pullback provides the chart
formula, and the continuous bilinear operator proves its smoothness.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped ContDiff Manifold
open TorusHodgeRiemann (wedgeCovector contDiff_wedgeCovector
  wedgeCovector_compContinuousLinearMap)

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

@[expose] public section

/-- Exterior multiplication of actual alternating tensors in each tangent fiber. -/
def wedgeField {k l : ℕ} (alpha : FormField E M k) (beta : FormField E M l) :
    FormField E M (k + l) :=
  fun x => wedgeCovector (alpha x) (beta x)

/-- The exterior product in a chart is the exterior product of the actual
pulled-back coordinate expressions. -/
theorem chartForm_wedgeField {k l : ℕ} (alpha : FormField E M k) (beta : FormField E M l)
    (x : M) (y : E) :
    chartForm (wedgeField alpha beta) x y =
      wedgeCovector (chartForm alpha x y) (chartForm beta x y) :=
  wedgeCovector_compContinuousLinearMap _ _ _

variable [FiniteDimensional ℝ E]

/-- The wedge of genuine smooth differential forms is again smooth. -/
def SmoothForm.wedge {k l : ℕ} (alpha : SmoothForm E M k) (beta : SmoothForm E M l) :
    SmoothForm E M (k + l) :=
  ⟨wedgeField alpha.field beta.field, fun x => by
    have h := (contDiff_wedgeCovector (E := E) k l).comp_contDiffOn
      ((alpha.smooth_chart x).prodMk (beta.smooth_chart x))
    exact h.congr (fun y _ => chartForm_wedgeField alpha.field beta.field x y)⟩

/-- Evaluation of the smooth exterior product is the native covector wedge. -/
@[simp]
theorem SmoothForm.wedge_field {k l : ℕ} (alpha : SmoothForm E M k) (beta : SmoothForm E M l)
    (x : M) :
    (alpha.wedge beta).field x = wedgeCovector (alpha.field x) (beta.field x) :=
  rfl

end

end

end TruthMines.Core.Geometry.Hodge
