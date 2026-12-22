module

public import TruthMines.BlackHoleUniqueness.Defs
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex

/-!
# Levi-Civita connection and the existing four-dimensional component interface

The entries are the original application's `christoffel4`, not a second
formula. The metric and derivative on the left are the existing intrinsic
objects on the Mathlib tangent bundle. No global coordinates, time orientation
or flatness are assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Matrix of the actual intrinsic metric in the chart's coordinate fields.
Only its germ on the open chart target is geometrically meaningful. -/
def metricInChart4 (g : PseudoRiemannianMetric I₄ M) (c : M) : Sym2Field4 := fun y i j =>
  let x := (extChartAt I₄ c).symm y
  g.form x (frameVector c (basisVec4 i) x) (frameVector c (basisVec4 j) x)

/-- True component of a geometric connection applied to two coordinate fields. -/
def connectionComponent4 (cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (c x : M) (k i j : Fin 4) : ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt I₄ c) x)
    (mfderiv I₄ I₄ (extChartAt I₄ c) x
      (cov (frameVector c (basisVec4 j)) x (frameVector c (basisVec4 i) x)))) k

/-- A single smooth intrinsic connection, with the project coordinate formula in
every chart on its source. This proposition is a target, not a proof. -/
def intrinsicChartLeviCivita4 (M : Type*) [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold I₄ ∞ M] : Prop :=
  ∀ g : PseudoRiemannianMetric I₄ M,
    ∃ cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      cov.ContMDiffCovariantDerivative ∞ ∧ g.Compatible cov ∧ cov.torsion = 0 ∧
      (∀ (c x : M), x ∈ (chartAt Vec4 c).source → ∀ k i j : Fin 4,
        connectionComponent4 cov c x k i j = christoffel4 (metricInChart4 g c) ((extChartAt I₄ c) x) k i j) ∧
      ∀ alt : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
        g.Compatible alt → alt.torsion = 0 → ∀ (p : M) (Y : PseudoRiemannianMetric.TangentField I₄ M),
          MDifferentiableAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,Vec4)) (fun q => TotalSpace.mk' Vec4 q (Y q)) p → ∀ X : TangentSpace I₄ p, alt Y p X = cov Y p X

end TruthMines.BlackHoleUniqueness.ManifoldConnection
