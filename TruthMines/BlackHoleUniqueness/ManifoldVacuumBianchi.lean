module

public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.BlackHoleUniqueness.DifferentialBianchi4
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence

/-!
# Source-free differential Bianchi equation of genuine vacuum curvature

The target traces the endomorphism made from the actual manifold connection and
three arbitrary smooth field germs. The goal is not a coordinate-only equation
or a statement about an independent Weyl field.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

theorem nativeVacuumInEveryChart (g : LorentzianMetric I₄ M) (hv : g.IsVacuum)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) :
    SatisfiesEinsteinVacuum4 (metricInChart4 g.toPseudoRiemannianMetric c) c.target := by
  obtain ⟨D,hg,ht,hs,hr⟩ := hv
  refine ⟨c.open_target,?_,?_,?_⟩
  · intro i j z hz
    exact (metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc i j hz).contDiffWithinAt
  · intro z hz
    simpa only [c.right_inv hz] using chart_has_lorentzian_signature g c hc (c.map_target hz)
  · intro z hz b k
    have h := ricciTensor4_chart g.toPseudoRiemannianMetric D hg ht c hc (c.map_target hz) b k
    rw [c.right_inv hz,hr (c.symm z)] at h
    exact h.symm

/-- Every true four-dimensional vacuum metric has one compatible torsion-free
connection whose actual curvature has identically vanishing divergence, tested
against arbitrary smooth vector field germs on any open set. -/
def VacuumDifferentialBianchi4.{u} : Prop :=
  ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
    (g : LorentzianMetric I₄ N), g.IsVacuum →
    ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : N → Type _),
      g.toPseudoRiemannianMetric.Compatible D ∧ ∃ ht : D.torsion = 0,
      ∃ hs : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U,
        (∀ p : N, ricciTensor D hs ht p = 0) ∧
        ∀ U : Set N, IsOpen U → ∀ p ∈ U,
          ∀ X Y Z : PseudoRiemannianMetric.TangentField I₄ N,
            ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U →
            ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U →
            ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U →
            curvatureDivergence D hs ht X Y Z p = 0

end TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
