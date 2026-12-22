module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.GaugeFixing
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# The Gaussian lattice gauge integral as a determinant

With the divergence as gauge condition the Gaussian integral over the lattice gauge field with
quadratic action `curlAction` is `C ^ (3 V) / det Δ`, where `Δ` is the covariant Laplacian of the
flat field on the `V` lattice sites and `C` is a universal constant.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

theorem lintegral_pi_pow {κ X : Type*} [Fintype κ] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ≠ ∞) :
    ∫⁻ y : κ → X, ∏ k, f (y k) = (∫⁻ x, f x) ^ Fintype.card κ := by
  let : IsFiniteMeasure ((volume : Measure X).withDensity f) := isFiniteMeasure_withDensity hfin
  have h := congrArg (fun m => m Set.univ)
    (finite_pi_withDensity (ι := κ) (volume : Measure X) (fun _ => f) fun _ => hf)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.pi_univ] at h
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Finset.prod_const,
    Finset.card_univ] at h
  exact h.symm

/-- The weight `exp (-|φ|² / 4)`. -/
noncomputable def quarterGauss {E : Type*} [Fintype E] (φ : E → Fin 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(algSq φ / 4)))

theorem measurable_quarterGauss {E : Type*} [Fintype E] : Measurable (quarterGauss (E := E)) :=
  (Real.continuous_exp.comp (continuous_algSq.div_const 4).neg).measurable.ennreal_ofReal

/-- The Gaussian integral over one adjoint vector. -/
noncomputable def colorGauss : ℝ≥0∞ :=
  ∫⁻ v : Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-((∑ c, v c ^ 2) / 4)))

theorem colorGauss_ne_top : colorGauss ≠ ∞ := by
  have h := (lintegral_exp_neg_algSq_lt_top (E := Unit) (b := 1 / 4) (by norm_num) 1).ne
  have h1 := (volume_preserving_funUnique Unit (Fin 3 → ℝ)).lintegral_comp
    (f := fun v : Fin 3 → ℝ => ENNReal.ofReal (Real.exp (-((∑ c, v c ^ 2) / 4)))) (by fun_prop)
  rw [colorGauss, ← h1]
  refine ne_of_eq_of_ne (lintegral_congr fun φ => ?_) h
  rw [one_mul]
  congr 3
  simp only [algSq, Finset.univ_unique, Finset.sum_singleton]
  change (∑ c, φ default c ^ 2) / 4 = _
  ring

theorem lintegral_quarterGauss (E : Type*) [Fintype E] :
    ∫⁻ φ : E → Fin 3 → ℝ, quarterGauss φ = colorGauss ^ Fintype.card E := by
  have h : ∀ φ : E → Fin 3 → ℝ, quarterGauss φ =
      ∏ e, ENNReal.ofReal (Real.exp (-((∑ c, φ e c ^ 2) / 4))) := by
    intro φ
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _, ← Real.exp_sum,
      Finset.sum_neg_distrib, ← Finset.sum_div]
    rfl
  rw [lintegral_congr h]
  exact lintegral_pi_pow (f := fun v : Fin 3 → ℝ =>
    ENNReal.ofReal (Real.exp (-((∑ c, v c ^ 2) / 4)))) (by fun_prop) colorGauss_ne_top

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem lintegral_quarterGauss_comp {B : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ)}
    (hB : LinearMap.det B ≠ 0) :
    ∫⁻ φ, quarterGauss (B φ) =
      ENNReal.ofReal |(LinearMap.det B)⁻¹| * colorGauss ^ Fintype.card (Site4D L) := by
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Site4D L → Fin 3 → ℝ)) hB
  have hm : Measurable B := B.continuous_of_finiteDimensional.measurable
  rw [← lintegral_map measurable_quarterGauss hm, h1, lintegral_smul_measure,
    lintegral_quarterGauss, smul_eq_mul]

/-- The weight of the gauge condition `divergence y = 0`. -/
noncomputable def divergenceWeight (y : Link4D L → Fin 3 → ℝ) : ℝ≥0∞ := quarterGauss (divergence y)

theorem measurable_divergenceWeight : Measurable (divergenceWeight (L := L)) :=
  measurable_quarterGauss.comp (divergence (L := L)).continuous_of_finiteDimensional.measurable

theorem gaugeMean_divergenceWeight (y : Link4D L → Fin 3 → ℝ) : gaugeMean divergenceWeight y =
    ENNReal.ofReal |(LinearMap.det (covLaplacian L))⁻¹| *
      colorGauss ^ Fintype.card (Site4D L) := by
  obtain ⟨φ₀, h0⟩ := (LinearMap.injective_iff_surjective.mp
    (covLaplacian_injective (L := L))) (divergence y)
  have h := lintegral_add_left_eq_self (μ := (volume : Measure (Site4D L → Fin 3 → ℝ)))
    (fun φ => quarterGauss (covLaplacian L φ)) φ₀
  rw [← lintegral_quarterGauss_comp det_covLaplacian_ne_zero, ← h]
  refine lintegral_congr fun φ => ?_
  rw [divergenceWeight, map_add, divergence_gaugeShift, ← h0, map_add]

theorem colorGauss_ne_zero : colorGauss ≠ 0 := by
  intro h0
  have hm : Measurable fun v : Fin 3 → ℝ =>
      ENNReal.ofReal (Real.exp (-((∑ c, v c ^ 2) / 4))) := by fun_prop
  obtain ⟨v, hv⟩ := ((lintegral_eq_zero_iff hm).mp h0).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hv

/-- Fields as four component fields. -/
def compEquiv (L : Fin 4 → ℕ) :
    (Link4D L → Fin 3 → ℝ) ≃ᵐ (Fin 4 → Site4D L → Fin 3 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) (Equiv.prodComm (Site4D L) (Fin 4))).trans
    (MeasurableEquiv.curry (Fin 4) (Site4D L) (Fin 3 → ℝ))

omit [∀ μ, NeZero (L μ)] in
theorem compEquiv_apply (y : Link4D L → Fin 3 → ℝ) (μ : Fin 4) : compEquiv L y μ = comp y μ := by
  funext x
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Fin 3 → ℝ)
    (Equiv.prodComm (Site4D L) (Fin 4)) y (x, μ)

theorem measurePreserving_compEquiv : MeasurePreserving (compEquiv L) :=
  (measurePreserving_curry_pi fun _ : Fin 4 × Site4D L => (volume : Measure (Fin 3 → ℝ))).comp
    (volume_measurePreserving_piCongrLeft (fun _ => Fin 3 → ℝ)
      (Equiv.prodComm (Site4D L) (Fin 4)))

theorem lintegral_curl_divergence : ∫⁻ y : Link4D L → Fin 3 → ℝ,
    ENNReal.ofReal (Real.exp (-curlAction y)) * divergenceWeight y =
      (∫⁻ φ : Site4D L → Fin 3 → ℝ,
        ENNReal.ofReal (Real.exp (-(fieldInner φ (covLaplacian L φ) / 4)))) ^ 4 := by
  obtain ⟨B, hB, hdet⟩ := exists_sqrt_covLaplacian L
  have hB0 : LinearMap.det B ≠ 0 := fun h => det_covLaplacian_ne_zero (L := L) (by
    rw [← hdet, h, zero_pow two_ne_zero])
  let f : (Site4D L → Fin 3 → ℝ) → ℝ≥0∞ := fun φ =>
    ENNReal.ofReal (Real.exp (-(fieldInner φ (covLaplacian L φ) / 4)))
  have hfB : ∀ φ, f φ = quarterGauss (B φ) := fun φ => by rw [quarterGauss, hB]
  have hfm : Measurable f := by
    rw [funext hfB]
    exact measurable_quarterGauss.comp B.continuous_of_finiteDimensional.measurable
  have hfin : ∫⁻ φ, f φ ≠ ∞ := by
    rw [lintegral_congr hfB, lintegral_quarterGauss_comp hB0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top colorGauss_ne_top)
  have h1 := lintegral_pi_pow (κ := Fin 4) hfm hfin
  rw [Fintype.card_fin] at h1
  have hm : Measurable fun y : Fin 4 → Site4D L → Fin 3 → ℝ => ∏ μ, f (y μ) :=
    Finset.measurable_prod _ fun μ _ => hfm.comp (measurable_pi_apply μ)
  refine Eq.trans ?_ h1
  refine Eq.trans (lintegral_congr fun y => ?_)
    (measurePreserving_compEquiv.lintegral_comp hm)
  simp only [compEquiv_apply, f]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← curlAction_add_divergence, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

/-- **The Gaussian lattice gauge integral.** -/
theorem gaussianPartition_eq {η : ℝ} (hη : 0 < η) : gaussianPartition L η =
    colorGauss ^ (3 * Fintype.card (Site4D L)) /
      ENNReal.ofReal (LinearMap.det (covLaplacian L)) := by
  obtain ⟨B, hB, hdet⟩ := exists_sqrt_covLaplacian L
  have hD := det_covLaplacian_pos (L := L)
  have hB0 : LinearMap.det B ≠ 0 := fun h => hD.ne' (by rw [← hdet, h, zero_pow two_ne_zero])
  have hQ : Measurable fun y : Link4D L → Fin 3 → ℝ =>
      ENNReal.ofReal (Real.exp (-curlAction y)) := by
    have h : Continuous fun y : Link4D L → Fin 3 → ℝ => curlAction y := by
      unfold curlAction latticeCurl transport
      fun_prop
    exact (Real.continuous_exp.comp h.neg).measurable.ennreal_ofReal
  have hψ : Measurable fun y : Link4D L → Fin 3 → ℝ =>
      ENNReal.ofReal (Real.exp (-(η * algSq y))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_algSq).neg).measurable.ennreal_ofReal
  have hg0 : colorGauss ^ Fintype.card (Site4D L) ≠ 0 := pow_ne_zero _ colorGauss_ne_zero
  have hg1 : colorGauss ^ Fintype.card (Site4D L) ≠ ∞ := ENNReal.pow_ne_top colorGauss_ne_top
  have hH0 : ENNReal.ofReal |(LinearMap.det (covLaplacian L))⁻¹| *
      colorGauss ^ Fintype.card (Site4D L) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hD.ne'))).ne' hg0
  have hH1 : ENNReal.ofReal |(LinearMap.det (covLaplacian L))⁻¹| *
      colorGauss ^ Fintype.card (Site4D L) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1
  have h1 := gauge_independence hQ hψ measurable_divergenceWeight
    (fun y φ => by simp only [curlAction, latticeCurl_add_gaugeShift])
    (fun y => ⟨(gaugeAverage_pos η y).ne', gaugeAverage_ne_top hη y⟩)
    (fun y => by rw [gaugeMean_divergenceWeight]; exact ⟨hH0, hH1⟩)
  refine Eq.trans h1 ?_
  simp only [gaugeMean_divergenceWeight]
  have h2 : ∀ y : Link4D L → Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-curlAction y)) /
      (ENNReal.ofReal |(LinearMap.det (covLaplacian L))⁻¹| * colorGauss ^ Fintype.card (Site4D L)) *
        divergenceWeight y = (ENNReal.ofReal |(LinearMap.det (covLaplacian L))⁻¹| *
          colorGauss ^ Fintype.card (Site4D L))⁻¹ *
            (ENNReal.ofReal (Real.exp (-curlAction y)) * divergenceWeight y) := fun y => by
    rw [div_eq_mul_inv]; ring
  have h3 : ∫⁻ φ : Site4D L → Fin 3 → ℝ,
      ENNReal.ofReal (Real.exp (-(fieldInner φ (covLaplacian L φ) / 4))) =
        ENNReal.ofReal |(LinearMap.det B)⁻¹| * colorGauss ^ Fintype.card (Site4D L) := by
    rw [← lintegral_quarterGauss_comp hB0]
    refine lintegral_congr fun φ => ?_
    rw [quarterGauss, hB]
  rw [lintegral_congr h2, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hH0),
    lintegral_curl_divergence, h3, mul_comm 3, pow_mul]
  obtain ⟨r, hr, hgr⟩ : ∃ r : ℝ, 0 < r ∧ colorGauss ^ Fintype.card (Site4D L) = ENNReal.ofReal r :=
    ⟨_, ENNReal.toReal_pos hg0 hg1, (ENNReal.ofReal_toReal hg1).symm⟩
  have hb : 0 < |(LinearMap.det B)⁻¹| := abs_pos.mpr (inv_ne_zero hB0)
  have hd : 0 < |(LinearMap.det (covLaplacian L))⁻¹| := abs_pos.mpr (inv_ne_zero hD.ne')
  rw [hgr, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hD]
  congr 1
  have h4 : |(LinearMap.det B)⁻¹| ^ 4 = ((LinearMap.det (covLaplacian L)) ^ 2)⁻¹ := by
    rw [← hdet, show 4 = 2 * 2 from rfl, pow_mul, sq_abs, inv_pow, inv_pow]
  rw [mul_pow, h4, abs_of_pos (inv_pos.mpr hD)]
  field_simp

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
