module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.OrbitLimit

/-!
# Weak-coupling limit of the partition function with flux

With `β = t²` and `V` lattice sites, `t ^ (9 V)` times the partition function converges to a
Gaussian integral over lattice gauge fields.  The flux through the long directions costs an
exponentially small factor and does not contribute.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Filter Topology TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The quadratic part of the twisted action at `flatField`. -/
noncomputable def curlAction (y : Link4D L → Fin 3 → ℝ) : ℝ := ∑ p, ∑ c, latticeCurl y p c ^ 2 / 4

/-- The Gaussian integral with gauge-fixing weight `exp (-η |y|²)`, normalized by the average of the
weight over infinitesimal gauge transformations. -/
noncomputable def gaussianPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Link4D L → Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-curlAction y)) / gaugeAverage η y *
    ENNReal.ofReal (Real.exp (-(η * algSq y)))

/-- The Boltzmann weight without flux in the long directions. -/
noncomputable def boltzmann (t : ℝ) (U : GaugeConfig 2 L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t ^ 2 * twistedAction 0 U)))

theorem measurable_boltzmann (t : ℝ) : Measurable (boltzmann (L := L) t) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_twistedAction 0)).neg).measurable.ennreal_ofReal

/-- The integrand after averaging over the symmetries and translating by `flatField`. -/
noncomputable def fluxIntegrand (η t : ℝ) (V : GaugeConfig 2 L) : ℝ≥0∞ :=
  boltzmann t (V * flatField L) / (ENNReal.ofReal (t ^ (3 * Fintype.card (Site4D L))) *
    orbitWeight (η * t ^ 2) (V * flatField L)) * bump (η * t ^ 2) (V * flatField L)

theorem measurable_fluxIntegrand (η t : ℝ) : Measurable (fluxIntegrand (L := L) η t) := by
  have h : Measurable fun V : GaugeConfig 2 L => V * flatField L := measurable_mul_const _
  exact (((measurable_boltzmann t).comp h).div
    (((measurable_orbitWeight _).comp h).const_mul _)).mul ((measurable_bump _).comp h)

theorem card_link : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem lintegral_boltzmann_eq {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t) :
    ENNReal.ofReal (t ^ (9 * Fintype.card (Site4D L))) *
        ∫⁻ U, boltzmann t U ∂(configHaar 2 L) =
      4 * (ENNReal.ofReal (t ^ (3 * Fintype.card (Link4D L))) *
        ∫⁻ V, fluxIntegrand η t V ∂(configHaar 2 L)) := by
  let n := 3 * Fintype.card (Site4D L)
  have hn0 : ENNReal.ofReal (t ^ n) ≠ 0 := by simpa using pow_pos ht n
  have hn1 : ENNReal.ofReal (t ^ n) ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 := lintegral_eq_orbitWeight (F := boltzmann (L := L) t) (measurable_boltzmann t)
    (fun g U => by unfold boltzmann; rw [twistedAction_gaugeTransform])
    (fun z U => by unfold boltzmann; rw [twistedAction_longCenter])
    (κ := η * t ^ 2) (by positivity)
  have h2 := lintegral_mul_right_eq_self (μ := configHaar 2 L)
    (fun U => boltzmann t U / orbitWeight (η * t ^ 2) U * bump (η * t ^ 2) U) (flatField L)
  have h3 : ∀ V : GaugeConfig 2 L, boltzmann t (V * flatField L) /
      orbitWeight (η * t ^ 2) (V * flatField L) * bump (η * t ^ 2) (V * flatField L) =
        ENNReal.ofReal (t ^ n) * fluxIntegrand η t V := by
    intro V
    unfold fluxIntegrand
    rw [← mul_assoc, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hn0 hn1]
  rw [h1, ← h2, lintegral_congr h3, lintegral_const_mul _ (measurable_fluxIntegrand η t),
    mul_left_comm, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← pow_add,
    card_link]
  congr 5
  simp only [n]
  ring

theorem tendsto_fluxIntegrand {η : ℝ} (hη : 0 < η) (y : Link4D L → Fin 3 → ℝ) :
    Tendsto (fun t => fluxIntegrand η t fun e => pauliExp (t⁻¹ • y e)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-curlAction y)) /
        (2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y)) *
          ENNReal.ofReal (Real.exp (-(η * algSq y))))) := by
  have h1 : Tendsto (fun t => boltzmann t (nearFlat y t)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-curlAction y)))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (tendsto_twistedAction y).neg)
  have h2 : Tendsto (fun t => bump (η * t ^ 2) (nearFlat y t)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(η * algSq y))))) := by
    refine (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
      ((tendsto_devSq y).const_mul η).neg)).congr fun t => ?_
    unfold bump nearFlat
    rw [flatDev_mul_flatField fun e => pauliExp (t⁻¹ • y e), Function.comp_apply, mul_assoc]
    rfl
  have h3 := tendsto_orbitWeight hη y
  have hk0 : haarConst ^ Fintype.card (Site4D L) ≠ 0 := pow_ne_zero _ haarConst_ne_zero
  have hk1 : haarConst ^ Fintype.card (Site4D L) ≠ ∞ := ENNReal.pow_ne_top haarConst_ne_top
  have hD0 : 2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hk0 (gaugeAverage_pos η y).ne')
  have hD1 : 2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hk1 (gaugeAverage_ne_top hη y))
  have h4 := ENNReal.Tendsto.div h1 (Or.inr hD0) h3 (Or.inl hD1)
  have hne : ENNReal.ofReal (Real.exp (-curlAction y)) /
      (2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y)) ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top hD0
  exact ENNReal.Tendsto.mul h4 (Or.inr ENNReal.ofReal_ne_top) h2 (Or.inr hne)

theorem tendsto_lintegral_boltzmann {η : ℝ} (hη : 0 < η) (hη1 : 2 * η * coercivity L ≤ 1) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (9 * Fintype.card (Site4D L))) *
      ∫⁻ U, boltzmann t U ∂(configHaar 2 L)) atTop
        (𝓝 (2 * (haarConst ^ (3 * Fintype.card (Site4D L)) * gaussianPartition L η))) := by
  obtain ⟨c, T, hc, hT, hcT⟩ := exists_exp_action_le L hη.le hη1
  have hb : ∀ᶠ t in atTop, ∀ V : GaugeConfig 2 L, fluxIntegrand η t V ≤
      ENNReal.ofReal (c⁻¹ * Real.exp (-(η * t ^ 2 * devSq V))) := by
    filter_upwards [eventually_ge_atTop T] with t ht V
    rw [ENNReal.ofReal_mul (inv_pos.mpr hc).le]
    refine mul_le_mul' ?_ (le_of_eq ?_)
    · refine ENNReal.div_le_of_le_mul ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (hcT t ht (V * flatField L)) _)
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rfl
    · have h := flatDev_mul_flatField V
      change ENNReal.ofReal (Real.exp (-(η * t ^ 2 * flatDev fun e => V e * flatField L e))) = _
      rw [h]
      rfl
  have h1 := tendsto_haar_scaling (fluxIntegrand (L := L) η) _ c⁻¹ η hη
    (measurable_fluxIntegrand η) hb (tendsto_fluxIntegrand hη)
  have h2 := ENNReal.Tendsto.const_mul (a := 4) h1 (Or.inr ENNReal.ofNat_ne_top)
  have hk0 : haarConst ^ Fintype.card (Site4D L) ≠ 0 := pow_ne_zero _ haarConst_ne_zero
  have hk1 : haarConst ^ Fintype.card (Site4D L) ≠ ∞ := ENNReal.pow_ne_top haarConst_ne_top
  have h3 : 4 * (haarConst ^ Fintype.card (Link4D L) * ∫⁻ y : Link4D L → Fin 3 → ℝ,
      ENNReal.ofReal (Real.exp (-curlAction y)) /
        (2 * (haarConst ^ Fintype.card (Site4D L) * gaugeAverage η y)) *
          ENNReal.ofReal (Real.exp (-(η * algSq y)))) =
      2 * (haarConst ^ (3 * Fintype.card (Site4D L)) * gaussianPartition L η) := by
    set k := haarConst ^ Fintype.card (Site4D L) with hk
    have h4 : ∀ y : Link4D L → Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-curlAction y)) /
        (2 * (k * gaugeAverage η y)) * ENNReal.ofReal (Real.exp (-(η * algSq y))) =
          (2 * k)⁻¹ * (ENNReal.ofReal (Real.exp (-curlAction y)) / gaugeAverage η y *
            ENNReal.ofReal (Real.exp (-(η * algSq y)))) := by
      intro y
      rw [← mul_assoc 2, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (mul_ne_zero two_ne_zero hk0))
          (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hk1))]
      ring
    rw [lintegral_congr h4, lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero hk0))]
    change 4 * (haarConst ^ Fintype.card (Link4D L) * ((2 * k)⁻¹ * gaussianPartition L η)) = _
    have h5 : haarConst ^ Fintype.card (Link4D L) = haarConst ^ (3 * Fintype.card (Site4D L)) * k := by
      rw [hk, ← pow_add, card_link]
      congr 1
      ring
    have h6 : 2 * k * (2 * k)⁻¹ = 1 := ENNReal.mul_inv_cancel (mul_ne_zero two_ne_zero hk0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hk1)
    rw [h5]
    calc 4 * (haarConst ^ (3 * Fintype.card (Site4D L)) * k * ((2 * k)⁻¹ * gaussianPartition L η))
        = 2 * (haarConst ^ (3 * Fintype.card (Site4D L)) * gaussianPartition L η) *
            (2 * k * (2 * k)⁻¹) := by ring
      _ = _ := by rw [h6, mul_one]
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (lintegral_boltzmann_eq hη.le ht).symm

theorem fluxPartition_one_le (t : ℝ) : fluxPartition L 1 (t ^ 2) ≤
    Real.exp (-(((370 * scale L) ^ 2)⁻¹ * t ^ 2)) := by
  have hs := one_le_scale (L := L)
  have h : ∀ U : GaugeConfig 2 L, Real.exp (-(t ^ 2 * twistedAction 1 U)) ≤
      Real.exp (-(((370 * scale L) ^ 2)⁻¹ * t ^ 2)) := by
    intro U
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 : ((370 * scale L) ^ 2)⁻¹ ≤ twistedAction 1 U := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
      exact one_le_twistedAction_one U
    calc _ = t ^ 2 * ((370 * scale L) ^ 2)⁻¹ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  refine (integral_mono (integrable_exp_twistedAction 1 (t ^ 2)) (integrable_const _) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- The weak-coupling limit of the partition function with flux. -/
theorem tendsto_twistedPartition {η : ℝ} (hη : 0 < η) (hη1 : 2 * η * coercivity L ≤ 1) :
    Tendsto (fun t => ENNReal.ofReal (t ^ (9 * Fintype.card (Site4D L)) *
      twistedPartition L (t ^ 2))) atTop
        (𝓝 (haarConst ^ (3 * Fintype.card (Site4D L)) * gaussianPartition L η)) := by
  let n := 9 * Fintype.card (Site4D L)
  have hs := one_le_scale (L := L)
  have h0 := ENNReal.Tendsto.const_mul (a := 2⁻¹) (tendsto_lintegral_boltzmann hη hη1)
    (Or.inr (ENNReal.inv_ne_top.mpr two_ne_zero))
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h0
  have h1 : Tendsto (fun t => ENNReal.ofReal (t ^ n * (fluxPartition L 1 (t ^ 2) / 2))) atTop
      (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal (tendsto_pow_mul_exp_neg_sq n 1
      (κ := ((370 * scale L) ^ 2)⁻¹) (by positivity))
    rw [ENNReal.ofReal_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht n))
    rw [one_mul]
    linarith [fluxPartition_one_le (L := L) t, fluxPartition_pos (L := L) 1 (t ^ 2)]
  have h3 := h0.add h1
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h4 : ENNReal.ofReal (fluxPartition L 0 (t ^ 2)) = ∫⁻ U, boltzmann t U ∂(configHaar 2 L) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_twistedAction 0 (t ^ 2))
      (Eventually.of_forall fun _ => Real.exp_nonneg _)
  have h5 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hp := pow_nonneg ht n
  have h6 := (fluxPartition_pos (L := L) 0 (t ^ 2)).le
  have h7 := (fluxPartition_pos (L := L) 1 (t ^ 2)).le
  rw [← h4, h5, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), twistedPartition]
  congr 1
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
