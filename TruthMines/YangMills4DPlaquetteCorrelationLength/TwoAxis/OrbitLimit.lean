module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.HaarScaling
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.Linearization
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.OrbitBounds

/-!
# Weak-coupling limit of the partition function with flux

The rescaled partition function converges to a Gaussian integral over fields with the gauge-fixing
weight `exp (-η * |y|²)` divided by its average over infinitesimal gauge transformations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Filter Topology TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

/-- The density of Haar measure on `SU(2)` at the identity in exponential coordinates. -/
noncomputable def haarConst : ℝ≥0∞ := Classical.choose exists_haar_scaling

theorem haarConst_ne_zero : haarConst ≠ 0 := (Classical.choose_spec exists_haar_scaling).1

theorem haarConst_ne_top : haarConst ≠ ∞ := (Classical.choose_spec exists_haar_scaling).2.1

theorem tendsto_haar_scaling {E : Type} [Fintype E] (f : ℝ → (E → SUN 2) → ℝ≥0∞)
    (φ : (E → Fin 3 → ℝ) → ℝ≥0∞) (C η : ℝ) (hη : 0 < η) (hf : ∀ t, Measurable (f t))
    (hb : ∀ᶠ t in atTop, ∀ U, f t U ≤ ENNReal.ofReal (C * Real.exp (-(η * t ^ 2 * devSq U))))
    (hl : ∀ y, Tendsto (fun t => f t fun e => pauliExp (t⁻¹ • y e)) atTop (𝓝 (φ y))) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (3 * Fintype.card E)) *
      ∫⁻ U, f t U ∂(Measure.pi fun _ => sunHaar 2)) atTop
        (𝓝 (haarConst ^ Fintype.card E * ∫⁻ y, φ y)) :=
  (Classical.choose_spec exists_haar_scaling).2.2 f φ C η hη hf hb hl

theorem tendsto_devSq {E : Type*} [Fintype E] (y : E → Fin 3 → ℝ) :
    Tendsto (fun t : ℝ => t ^ 2 * devSq fun e => pauliExp (t⁻¹ • y e)) atTop (𝓝 (algSq y)) := by
  have h : ∀ e, Tendsto (fun t : ℝ => t ^ 2 * sd (pauliExp (t⁻¹ • y e)) 1 ^ 2) atTop
      (𝓝 (∑ c, y e c ^ 2)) := fun e => by
    have h1 := (hasTangent_pauliExp (y e)).tendsto_sd
    rwa [hsNormSq_I_smul_pauliAlg] at h1
  refine (tendsto_finsetSum Finset.univ fun e _ => h e).congr fun t => ?_
  rw [devSq, Finset.mul_sum]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The weight `1` if the trace at the origin is positive, `0` if it is negative. -/
noncomputable def halfWeight (g : Site4D L → SUN 2) : ℝ≥0∞ :=
  if 0 < (g 0).1.trace.re then 1 else if (g 0).1.trace.re = 0 then 2⁻¹ else 0

omit [∀ μ, NeZero (L μ)] in
theorem halfWeight_le_one (g : Site4D L → SUN 2) : halfWeight g ≤ 1 := by
  unfold halfWeight
  split_ifs
  · exact le_rfl
  · exact ENNReal.inv_le_one.mpr one_le_two
  · exact zero_le

omit [∀ μ, NeZero (L μ)] in
theorem halfWeight_eq_zero {g : Site4D L → SUN 2} (h : ¬ 0 ≤ (g 0).1.trace.re) :
    halfWeight g = 0 := by
  rw [halfWeight, ite_eq_right (fun h1 => h h1.le), ite_eq_right (fun h1 => h h1.ge)]

omit [∀ μ, NeZero (L μ)] in
theorem halfWeight_add (g : Site4D L → SUN 2) :
    halfWeight g + halfWeight (fun x => negOne * g x) = 1 := by
  have h : (negOne * g 0).1.trace.re = -(g 0).1.trace.re := by
    rw [negOne_mul_val, Matrix.trace_neg, Complex.neg_re]
  unfold halfWeight
  rw [h]
  rcases lt_trichotomy (g 0).1.trace.re 0 with h1 | h1 | h1
  · rw [ite_eq_right h1.not_gt, ite_eq_right h1.ne, ite_eq_left (neg_pos.mpr h1), zero_add]
  · rw [h1]; simp [ENNReal.inv_two_add_inv_two]
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (neg_nonpos.mpr h1.le)),
      ite_eq_right (neg_ne_zero.mpr h1.ne'), add_zero]

theorem measurable_halfWeight : Measurable (halfWeight (L := L)) := by
  have h : Measurable fun g : Site4D L → SUN 2 => (g 0).1.trace.re :=
    (continuous_trace_re.comp (continuous_apply (0 : Site4D L))).measurable
  exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const
    (Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const measurable_const)

theorem lintegral_eq_two_mul_halfWeight {f : (Site4D L → SUN 2) → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ g, f (fun x => negOne * g x) = f g) :
    ∫⁻ g, f g ∂(siteHaar L) = 2 * ∫⁻ g, halfWeight g * f g ∂(siteHaar L) := by
  have h1 : ∫⁻ g, halfWeight (fun x => negOne * g x) * f g ∂(siteHaar L) =
      ∫⁻ g, halfWeight g * f g ∂(siteHaar L) := by
    have h2 := lintegral_mul_left_eq_self (μ := siteHaar L) (fun g => halfWeight g * f g)
      (fun _ : Site4D L => negOne)
    refine Eq.trans (lintegral_congr fun g => ?_) h2
    change _ = halfWeight (fun x => negOne * g x) * f (fun x => negOne * g x)
    rw [h]
  have h3 : ∀ g, f g = halfWeight g * f g + halfWeight (fun x => negOne * g x) * f g := fun g => by
    rw [← add_mul, halfWeight_add, one_mul]
  have h4 := lintegral_add_left (μ := siteHaar L) (f := fun g => halfWeight g * f g)
    (measurable_halfWeight.mul hf) (fun g => halfWeight (fun x => negOne * g x) * f g)
  rw [h1, ← two_mul] at h4
  exact (lintegral_congr h3).trans h4

omit [∀ μ, NeZero (L μ)] in
theorem tendsto_halfWeight (φ : Site4D L → Fin 3 → ℝ) :
    ∀ᶠ t : ℝ in atTop, halfWeight (fun x => pauliExp (t⁻¹ • φ x)) = 1 := by
  have h1 := (hasTangent_pauliExp (φ 0)).tendsto_one
  have h2 : Continuous fun X : Matrix (Fin 2) (Fin 2) ℂ => X.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have h3 := (h2.tendsto 1).comp h1
  have h4 : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by simp
  filter_upwards [h3.eventually (lt_mem_nhds h4)] with t ht
  exact ite_eq_left ht

/-- The Gaussian weight averaged over infinitesimal gauge transformations. -/
noncomputable def gaugeAverage (η : ℝ) (y : Link4D L → Fin 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ φ : Site4D L → Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-(η * algSq (y + gaugeShift φ))))

/-- The integrand of the limit of the orbit weight. -/
noncomputable def orbitIntegrand (η : ℝ) (y : Link4D L → Fin 3 → ℝ) (t : ℝ)
    (g : Site4D L → SUN 2) : ℝ≥0∞ :=
  halfWeight g * bump (η * t ^ 2) (longCenter 0 (gaugeTransform g (nearFlat y t)))

theorem orbitIntegrand_le {η : ℝ} (hη : 0 < η) (y : Link4D L → Fin 3 → ℝ) {t : ℝ} (ht : 0 < t)
    (g : Site4D L → SUN 2) : orbitIntegrand η y t g ≤ ENNReal.ofReal
      (Real.exp (η * algSq y) * Real.exp (-(η / stabConst L * t ^ 2 * devSq g))) := by
  by_cases hg : 0 ≤ (g 0).1.trace.re
  · refine (mul_le_of_le_one_left' (halfWeight_le_one g)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := sum_sd_one_le_flatDev hg (nearFlat y t)
    have h2 := sq_mul_flatDev_nearFlat_le y ht
    have hK := stabConst_pos (L := L)
    set q := flatDev (longCenter 0 (gaugeTransform g (nearFlat y t)))
    have h3 : devSq g / stabConst L ≤ q + flatDev (nearFlat y t) := by
      rw [div_le_iff₀ hK, mul_comm]
      exact h1
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ η * t ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 hη.le
    have h6 : η / stabConst L * t ^ 2 * devSq g = η * t ^ 2 * (devSq g / stabConst L) := by ring
    rw [h6]
    change η * (t ^ 2 * flatDev (nearFlat y t)) ≤ η * algSq y at h5
    linarith
  · rw [orbitIntegrand, halfWeight_eq_zero hg, zero_mul]
    exact zero_le

theorem tendsto_orbitIntegrand (η : ℝ) (y : Link4D L → Fin 3 → ℝ) (φ : Site4D L → Fin 3 → ℝ) :
    Tendsto (fun t => orbitIntegrand η y t fun x => pauliExp (t⁻¹ • φ x)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(η * algSq (y + gaugeShift φ)))))) := by
  have h1 := ((tendsto_flatDev_gaugeTransform y φ).const_mul η).neg
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h1)
  refine h2.congr' ?_
  filter_upwards [tendsto_halfWeight φ] with t ht
  rw [orbitIntegrand, ht, one_mul, longCenter_zero, bump, Function.comp_apply, mul_assoc]

theorem gaugeWeight_le {η : ℝ} (hη : 0 < η) (y : Link4D L → Fin 3 → ℝ)
    (φ : Site4D L → Fin 3 → ℝ) :
    ENNReal.ofReal (Real.exp (-(η * algSq (y + gaugeShift φ)))) ≤ ENNReal.ofReal
      (Real.exp (η * algSq y) * Real.exp (-(η / stabConst L * algSq φ))) := by
  have h1 := (((tendsto_devSq φ).const_mul (η / stabConst L)).neg)
  have h2 := ENNReal.tendsto_ofReal
    (((Real.continuous_exp.tendsto _).comp h1).const_mul (Real.exp (η * algSq y)))
  refine le_of_tendsto_of_tendsto (tendsto_orbitIntegrand η y φ) h2 ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine (orbitIntegrand_le hη y ht _).trans_eq ?_
  rw [Function.comp_apply, mul_assoc]

theorem gaugeAverage_ne_top {η : ℝ} (hη : 0 < η) (y : Link4D L → Fin 3 → ℝ) :
    gaugeAverage η y ≠ ∞ :=
  ((lintegral_mono (gaugeWeight_le hη y)).trans_lt (lintegral_exp_neg_algSq_lt_top
    (div_pos hη stabConst_pos) _)).ne

theorem continuous_algSq {E : Type*} [Fintype E] : Continuous (algSq (E := E)) :=
  continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp (continuous_apply e)).pow 2

omit [∀ μ, NeZero (L μ)] in
theorem continuous_gaugeShift :
    Continuous fun φ : Site4D L → Fin 3 → ℝ => gaugeShift φ := by
  refine continuous_pi fun e => continuous_pi fun c => ?_
  exact ((continuous_apply c).comp (continuous_apply e.1)).sub
    (continuous_const.mul ((continuous_apply c).comp (continuous_apply (shiftSite e.1 e.2))))

theorem measurable_gaugeWeight (η : ℝ) :
    Measurable fun p : (Link4D L → Fin 3 → ℝ) × (Site4D L → Fin 3 → ℝ) =>
      ENNReal.ofReal (Real.exp (-(η * algSq (p.1 + gaugeShift p.2)))) := by
  have h1 : Continuous fun p : (Link4D L → Fin 3 → ℝ) × (Site4D L → Fin 3 → ℝ) =>
      p.1 + gaugeShift p.2 := continuous_fst.add (continuous_gaugeShift.comp continuous_snd)
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_algSq.comp h1)).neg).measurable.ennreal_ofReal

theorem gaugeAverage_pos (η : ℝ) (y : Link4D L → Fin 3 → ℝ) : 0 < gaugeAverage η y := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have hm := (measurable_gaugeWeight (L := L) η).comp (measurable_prodMk_left (x := y))
  obtain ⟨φ, hφ⟩ := ((lintegral_eq_zero_iff hm).mp h0).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hφ

theorem tendsto_orbitWeight {η : ℝ} (hη : 0 < η) (y : Link4D L → Fin 3 → ℝ) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (3 * Fintype.card (Site4D L))) *
      orbitWeight (η * t ^ 2) (nearFlat y t)) atTop
        (𝓝 (2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y))) := by
  let n := 3 * Fintype.card (Site4D L)
  have hK := stabConst_pos (L := L)
  -- the trivial center transformation
  have h0 : Tendsto (fun t => ENNReal.ofReal (t ^ n) *
      ∫⁻ g, bump (η * t ^ 2) (longCenter 0 (gaugeTransform g (nearFlat y t))) ∂(siteHaar L)) atTop
        (𝓝 (2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y))) := by
    have h1 := tendsto_haar_scaling (orbitIntegrand η y)
      (fun φ => ENNReal.ofReal (Real.exp (-(η * algSq (y + gaugeShift φ)))))
      (Real.exp (η * algSq y)) (η / stabConst L) (div_pos hη hK)
      (fun t => measurable_halfWeight.mul (measurable_bump_gauge _ 0 _))
      (by filter_upwards [eventually_gt_atTop 0] with t ht using orbitIntegrand_le hη y ht)
      (tendsto_orbitIntegrand η y)
    have h2 := ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)
    refine h2.congr fun t => ?_
    rw [lintegral_eq_two_mul_halfWeight (measurable_bump_gauge _ 0 _), mul_left_comm]
    · rfl
    · intro g
      congr 2
      funext e
      simp only [gaugeTransform]
      have hn : (negOne : SUN 2)⁻¹ = negOne := inv_eq_of_mul_eq_one_left negOne_mul_negOne
      rw [mul_inv_rev, hn, negOne_comm (g e.1), mul_assoc (g e.1), negOne_comm (nearFlat y t e)]
      simp only [mul_assoc]
      rw [← negOne_comm, ← mul_assoc negOne negOne, negOne_mul_negOne, one_mul]
  -- the other center transformations
  have hz : ∀ z : ZMod 2 × ZMod 2, z ≠ 0 → Tendsto (fun t => ENNReal.ofReal (t ^ n) *
      ∫⁻ g, bump (η * t ^ 2) (longCenter z (gaugeTransform g (nearFlat y t))) ∂(siteHaar L)) atTop
        (𝓝 0) := by
    intro z hz
    have h1 := ENNReal.tendsto_ofReal (tendsto_pow_mul_exp_neg_sq n (Real.exp (η * algSq y))
      (κ := η / stabConst L) (div_pos hη hK))
    rw [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ENNReal.ofReal_mul (pow_nonneg ht.le n)]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (η * algSq y) *
      Real.exp (-(η / stabConst L * t ^ 2)))) fun g => ?_).trans (by simp)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 := one_le_flatDev_longCenter hz g (nearFlat y t)
    have h3 := sq_mul_flatDev_nearFlat_le y ht
    set q := flatDev (longCenter z (gaugeTransform g (nearFlat y t)))
    have h4 : 1 / stabConst L ≤ q + flatDev (nearFlat y t) := by
      rw [div_le_iff₀ hK, mul_comm]
      exact h2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ η * t ^ 2 by positivity)
    have h6 := mul_le_mul_of_nonneg_left h3 hη.le
    have h7 : η / stabConst L * t ^ 2 = η * t ^ 2 * (1 / stabConst L) := by ring
    rw [h7]
    change η * (t ^ 2 * flatDev (nearFlat y t)) ≤ η * algSq y at h6
    linarith
  have h : ∀ z ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)), Tendsto (fun t => ENNReal.ofReal (t ^ n) *
      ∫⁻ g, bump (η * t ^ 2) (longCenter z (gaugeTransform g (nearFlat y t))) ∂(siteHaar L)) atTop
        (𝓝 (if z = 0 then 2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y) else 0)) := by
    intro z _
    by_cases hz0 : z = 0
    · subst hz0; rw [ite_eq_left rfl]; exact h0
    · rw [ite_eq_right hz0]; exact hz z hz0
  have hs := tendsto_finsetSum _ h
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)] at hs
  refine hs.congr fun t => ?_
  rw [orbitWeight, Finset.mul_sum]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
