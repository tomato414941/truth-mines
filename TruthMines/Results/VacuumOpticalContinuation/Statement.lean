module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest

/-! # Optical continuation at an end of a maximal development -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
open Atlas
namespace Claim

/-- A uniform logarithmic gap for paired three-section readings at a missing tip.
The quantifiers permit using a separate smooth region in which to carry out
the null measurements. The clock matches the actual development metric. -/
def opticalContinuation.{u,v} : Prop :=
  ∀ Λ : ℝ, 2 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
    ∀ R : ℝ, 0 < R → ∀ (Φ : V → X), Window P S₀ R Λ Φ →
    ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
      [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : LorentzianMetric 𝓘(ℝ,V) M)
      (D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U),
    (∀ p, ricciTensor D hs ht p = 0) →
    ∀ (r : Past g D) (A : Clock g (form P Φ)) (d C L : ℝ) (ρ w : ℝ → ℝ),
      Covered r A d C L ρ w → Average w R δ →
      ∃ x : X, ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧
        ∀ q ∈ cone R, -a < q 0 → Φ q ∈ O

end Claim

end TruthMines.Results.VacuumOpticalContinuation
