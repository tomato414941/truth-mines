module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The integrated right regular representation of a compact group

Translations are integrated **at each Haar-`L²` vector**. Strong
continuity suffices; norm continuity of the representation as an
operator-valued function is neither required nor asserted.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [Measure.IsMulRightInvariant μ]

abbrev HaarL2 := Lp ℂ 2 μ

def rightRegular (g : G) : HaarL2 μ →ₗᵢ[ℂ] HaarL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x * g) (measurePreserving_mul_right μ g)

variable [CompactSpace G] [IsProbabilityMeasure μ]

abbrev haarToL2 : C(G, ℂ) →L[ℂ] HaarL2 μ :=
  ContinuousMap.toLp 2 μ ℂ

def rightTranslate (g : G) (F : C(G, ℂ)) : C(G, ℂ) :=
  F.comp ⟨fun x => x * g, continuous_id.mul continuous_const⟩

theorem rightRegular_haarToL2 (g : G) (F : C(G, ℂ)) :
    rightRegular μ g (haarToL2 μ F) = haarToL2 μ (rightTranslate g F) := by
  rfl

private theorem continuous_regular_toL2 (F : C(G, ℂ)) :
    Continuous (fun g : G => rightRegular μ g (haarToL2 μ F)) := by
  let A : C(G, C(G, ℂ)) := ContinuousMap.curry
    (F.comp ⟨fun p : G × G => p.2 * p.1, continuous_snd.mul continuous_fst⟩)
  have h : (fun g : G => rightRegular μ g (haarToL2 μ F)) = fun g => haarToL2 μ (A g) := by
    funext g
    rw [rightRegular_haarToL2]
    rfl
  rw [h]
  exact (haarToL2 μ).continuous.comp A.continuous

variable [μ.WeaklyRegular]

theorem continuous_rightRegular (v : HaarL2 μ) :
    Continuous (fun g : G => rightRegular μ g v) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have hDense : DenseRange (haarToL2 μ) :=
    ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ (by norm_num)
  obtain ⟨u, hu, hv⟩ := Metric.mem_closure_iff.mp (hDense v) (ε / 3) hδ
  obtain ⟨F, rfl⟩ := hu
  have hc : ∀ᶠ y in 𝓝 g, dist (rightRegular μ y (haarToL2 μ F))
      (rightRegular μ g (haarToL2 μ F)) < ε / 3 :=
    Metric.tendsto_nhds.mp (continuous_regular_toL2 μ F).continuousAt _ hδ
  filter_upwards [hc] with y hy
  calc
    dist (rightRegular μ y v) (rightRegular μ g v) ≤
        dist (rightRegular μ y v) (rightRegular μ y (haarToL2 μ F)) +
        dist (rightRegular μ y (haarToL2 μ F)) (rightRegular μ g (haarToL2 μ F)) +
        dist (rightRegular μ g (haarToL2 μ F)) (rightRegular μ g v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(rightRegular μ y).isometry.dist_eq, (rightRegular μ g).isometry.dist_eq]
      rw [dist_comm (haarToL2 μ F) v]
      linarith

private theorem integrable_weightedRight (f : C(G, ℂ)) (v : HaarL2 μ) :
    Integrable (fun g => f g • rightRegular μ g v) μ :=
  (f.continuous.smul (continuous_rightRegular μ v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem norm_rightIntegral_le (f : C(G, ℂ)) (v : HaarL2 μ) :
    ‖∫ g, f g • rightRegular μ g v ∂μ‖ ≤ ‖f‖ * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_weightedRight μ f v).norm
  calc
    (∫ g, ‖f g • rightRegular μ g v‖ ∂μ) ≤ ∫ _ : G, ‖f‖ * ‖v‖ ∂μ :=
      integral_mono hi (integrable_const _) (fun g => by
        rw [norm_smul, (rightRegular μ g).norm_map]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm g) (norm_nonneg v))
    _ = ‖f‖ * ‖v‖ := by simp

/-- The right regular representation integrated against a continuous function. -/
def rightConvolution (f : C(G, ℂ)) : HaarL2 μ →L[ℂ] HaarL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ g, f g • rightRegular μ g v ∂μ
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_weightedRight μ f v) (integrable_weightedRight μ f w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (f _) c, integral_smul] }
    ‖f‖ (norm_rightIntegral_le μ f)

theorem rightConvolution_apply (f : C(G, ℂ)) (v : HaarL2 μ) :
    rightConvolution μ f v = ∫ g, f g • rightRegular μ g v ∂μ :=
  rfl

theorem norm_rightConvolution_le (f : C(G, ℂ)) : ‖rightConvolution μ f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun v => by
    rw [rightConvolution_apply]
    exact norm_rightIntegral_le μ f v)

theorem rightConvolution_sub (f h : C(G, ℂ)) :
    rightConvolution μ (f - h) = rightConvolution μ f - rightConvolution μ h := by
  apply ContinuousLinearMap.ext
  intro v
  change rightConvolution μ (f - h) v = rightConvolution μ f v - rightConvolution μ h v
  simp only [rightConvolution_apply, ContinuousMap.sub_apply, sub_smul]
  exact integral_sub (integrable_weightedRight μ f v) (integrable_weightedRight μ h v)

def rightConvolutionₗ : C(G, ℂ) →ₗ[ℂ] (HaarL2 μ →L[ℂ] HaarL2 μ) where
  toFun := rightConvolution μ
  map_add' f h := by
    apply ContinuousLinearMap.ext
    intro v
    change rightConvolution μ (f + h) v = rightConvolution μ f v + rightConvolution μ h v
    simp only [rightConvolution_apply, ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable_weightedRight μ f v) (integrable_weightedRight μ h v)
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro v
    change rightConvolution μ (c • f) v = c • rightConvolution μ f v
    simp only [rightConvolution_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_smul, integral_smul]

@[simp] theorem rightConvolutionₗ_apply (f : C(G, ℂ)) :
    rightConvolutionₗ μ f = rightConvolution μ f :=
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
