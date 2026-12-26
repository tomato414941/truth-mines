module

public import TruthMines.Results.VacuumSimilarityRigidity.ZoomEnergy

/-! # Controlling the coordinate integral on a compact slab -/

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
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- Restriction need not have continuous boundary values. -/
private theorem weighted_patch (g : PseudoRiemannianMetric I₄ M)
    {e : OpenPartialHomeomorph M V} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {f : M → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂(chartMeasure g e)) =
      ∫ y in (e.extend I₄).target,
        chartVolumeDensity g e y * f ((e.extend I₄).symm y) := by
  have ht : MeasurableSet (e.extend I₄).target := measurableSet_extend_target e
  have hs := e.continuousOn_extend_symm.aemeasurable (μ := volume) ht
  have hρ := (chartVolumeDensity_contDiffOn g he).continuousOn.aemeasurable (μ := volume) ht
  rw [chartMeasure,integral_map (hs.mono_ac (withDensity_absolutelyContinuous _ _))
      hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun ht fun y _ => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (chartVolumeDensity_nonneg g e y)]

theorem chart_compact_upper (g : PseudoRiemannianMetric I₄ M)
    {u e : OpenPartialHomeomorph M V} (hu : u ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {S : Set V} (hk : IsCompact S) (ht : S ⊆ e.target) (hl : e.symm '' S ⊆ u.source)
    {f : M → ℝ} (hf : Continuous f) (hn : ∀ p, 0 ≤ f p)
    (hi : Integrable f (chartMeasure g u)) :
    (∫ y in S, chartVolumeDensity g e y * f (e.symm y)) ≤ ∫ p, f p ∂(chartMeasure g u) := by
  let W := e.symm '' S
  let F := W.indicator f
  have hw : MeasurableSet W := (hk.image_of_continuousOn (e.continuousOn_symm.mono ht)).measurableSet
  have supp : ∀ p, F p ≠ 0 → p ∈ u.source ∩ e.source := by
    intro p hp
    have h : p ∈ W := by_contra fun h => hp (indicator_of_notMem h _)
    refine ⟨hl h,?_⟩
    obtain ⟨y,hy,rfl⟩ := h
    exact e.map_target (ht hy)
  refine le_trans (b := ∫ p in W, f p ∂(chartMeasure g u)) ?_
    (setIntegral_le_integral hi (Eventually.of_forall hn))
  rw [← integral_indicator hw,weighted_patch g hu (hf.measurable.indicator hw),
    chartIntegral_eq_of_support_subset admissibleModel_boundaryless g hu he supp,flat_target]
  change _ ≤ ∫ y in e.target, chartVolumeDensity g e y * F (e.symm y)
  have hzero (y : V) (hy : y ∈ e.target \ S) :
      chartVolumeDensity g e y * F (e.symm y) = 0 := by
    have h : e.symm y ∉ W := by
      rintro ⟨z,hz,eq⟩
      have ha := congrArg e eq
      rw [e.right_inv (ht hz),e.right_inv hy.1] at ha
      exact hy.2 (ha ▸ hz)
    rw [show F (e.symm y) = 0 from indicator_of_notMem h _,mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet ht hzero]
  exact le_of_eq (setIntegral_congr_fun hk.measurableSet fun y hy => by
    rw [show F (e.symm y) = f (e.symm y) from indicator_of_mem
      (show e.symm y ∈ W from ⟨y,hy,rfl⟩) _])

end TruthMines.Results.VacuumOpticalContinuation
