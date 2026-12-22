module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.PauliChart
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# Concentration at the identity under product Haar measure

If functions `f t` on `SU(2)^E` are bounded by `C * exp (- η * t² * ∑ |U e - 1|²)` and converge
pointwise after rescaling the exponential coordinates by `1 / t`, then
`t ^ (3 |E|) * ∫ f t` converges to `c ^ |E|` times the Lebesgue integral of the limit, where the
constant `c` does not depend on `E` or `f`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Filter Topology TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

/-- The squared distance of a field from the identity. -/
noncomputable def devSq {E : Type*} [Fintype E] (U : E → SUN 2) : ℝ := ∑ e, sd (U e) 1 ^ 2

/-- The squared Euclidean norm of a Lie algebra valued field. -/
def algSq {E : Type*} [Fintype E] (y : E → Fin 3 → ℝ) : ℝ := ∑ e, ∑ a, y e a ^ 2

theorem integrable_prod_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Fin 3 → ℝ => ∏ a, Real.exp (-b * y a ^ 2)) :=
  Integrable.fintype_prod (f := fun _ x => Real.exp (-b * x ^ 2))
    fun _ => integrable_exp_neg_mul_sq hb

theorem integrable_pi_prod {E : Type*} [Fintype E] {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g) :
    Integrable (fun y : E → Fin 3 → ℝ => ∏ e, g (y e)) :=
  Integrable.fintype_prod (f := fun _ => g) fun _ => hg

theorem integrable_exp_neg_algSq {E : Type*} [Fintype E] {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : E → Fin 3 → ℝ => Real.exp (-(b * algSq y))) := by
  refine (integrable_pi_prod (E := E) (integrable_prod_exp hb)).congr (Eventually.of_forall fun y => ?_)
  simp only [← Real.exp_sum, algSq, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]

theorem lintegral_exp_neg_algSq_lt_top {E : Type*} [Fintype E] {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∫⁻ y : E → Fin 3 → ℝ, ENNReal.ofReal (C * Real.exp (-(b * algSq y))) < ∞ :=
  ((integrable_exp_neg_algSq hb).const_mul C).lintegral_lt_top

theorem tendsto_pow_mul_exp_neg_sq (n : ℕ) (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => t ^ n * (C * Real.exp (-(κ * t ^ 2)))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul |C|
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop κ⁻¹] with t ht ht1
  have h2 : t ≤ κ * t ^ 2 := by
    have h3 : 1 ≤ κ * t := by
      calc (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ hκ.ne').symm
        _ ≤ κ * t := mul_le_mul_of_nonneg_left ht1 hκ.le
    nlinarith
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg ht n), Real.abs_exp]
  have h4 : Real.exp (-(κ * t ^ 2)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg h2)
  calc t ^ n * (|C| * Real.exp (-(κ * t ^ 2))) ≤ t ^ n * (|C| * Real.exp (-t)) := by gcongr
    _ = |C| * (t ^ n * Real.exp (-t)) := by ring

/-- The constant relating Haar measure on `SU(2)` near the identity to Lebesgue measure. -/
theorem exists_haar_scaling : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    ∀ {E : Type} [Fintype E] (f : ℝ → (E → SUN 2) → ℝ≥0∞) (φ : (E → Fin 3 → ℝ) → ℝ≥0∞) (C η : ℝ),
      0 < η → (∀ t, Measurable (f t)) →
      (∀ᶠ t in atTop, ∀ U, f t U ≤ ENNReal.ofReal (C * Real.exp (-(η * t ^ 2 * devSq U)))) →
      (∀ y, Tendsto (fun t => f t fun e => pauliExp (t⁻¹ • y e)) atTop (𝓝 (φ y))) →
      Tendsto (fun t => ENNReal.ofReal (t ^ (3 * Fintype.card E)) *
        ∫⁻ U, f t U ∂(Measure.pi fun _ => sunHaar 2)) atTop
          (𝓝 (c ^ Fintype.card E * ∫⁻ y, φ y)) := by
  obtain ⟨r, δ, c, V, Φ, j, hr, hr1, hδ, hc, hV, hΦ, hj, hexp, hj0, hball, hVB, hB, hint⟩ :=
    exists_pauliChart
  refine ⟨ENNReal.ofReal c, by simpa using hc, ENNReal.ofReal_ne_top, ?_⟩
  intro E _ f φ C η hη hf hbound hlim
  let B : Set (Fin 3 → ℝ) := {y | ∑ a, y a ^ 2 < r ^ 2}
  have hBm : MeasurableSet B :=
    measurableSet_lt (Finset.measurable_sum _ fun a _ => (measurable_pi_apply a).pow_const 2)
      measurable_const
  let A : Set (E → SUN 2) := Set.univ.pi fun _ => V
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun _ => hV
  let ν : Measure (E → SUN 2) := Measure.pi fun _ => sunHaar 2
  let n := 3 * Fintype.card E
  let J : (Fin 3 → ℝ) → ℝ := fun y => c * max (j y) 0
  have hJ0 : ∀ y, 0 ≤ J y := fun y => mul_nonneg hc.le (le_max_right _ _)
  have hJc : Continuous J := continuous_const.mul (hj.max continuous_const)
  have hJB : ∀ y ∈ B, J y ≤ c * (3 / 2) := fun y hy =>
    mul_le_mul_of_nonneg_left (max_le (hB y hy).2.2.2 (by norm_num)) hc.le
  -- the part away from the identity
  have hfar : Tendsto (fun t => ENNReal.ofReal (t ^ n) * ∫⁻ U in Aᶜ, f t U ∂ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ n * (|C| * Real.exp (-(η * δ ^ 2 * t ^ 2)))))
        atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal
        (tendsto_pow_mul_exp_neg_sq n |C| (κ := η * δ ^ 2) (by positivity))
      rwa [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbound, eventually_ge_atTop 0] with t ht ht0
    have h2 : ∀ U ∈ Aᶜ, f t U ≤ ENNReal.ofReal (|C| * Real.exp (-(η * δ ^ 2 * t ^ 2))) := by
      intro U hU
      obtain ⟨e, he⟩ : ∃ e, U e ∉ V := by
        by_contra h
        push Not at h
        exact hU fun e _ => h e
      have h3 : δ ≤ sd (U e) 1 := not_lt.mp fun h => he (hball _ h)
      have h4 : δ ^ 2 ≤ devSq U := (pow_le_pow_left₀ hδ.le h3 2).trans
        (Finset.single_le_sum (f := fun e => sd (U e) 1 ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ e))
      refine (ht U).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_nonneg _)
        (abs_nonneg _)
      have h5 : 0 ≤ η * t ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    have h3 : ∫⁻ U in Aᶜ, f t U ∂ν ≤ ENNReal.ofReal (|C| * Real.exp (-(η * δ ^ 2 * t ^ 2))) := by
      refine (setLIntegral_mono measurable_const h2).trans ?_
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one
    rw [ENNReal.ofReal_mul (pow_nonneg ht0 n)]
    exact mul_le_mul_right h3 _
  -- the part near the identity in exponential coordinates
  let G : ℝ → (E → Fin 3 → ℝ) → ℝ≥0∞ := fun t => (Set.univ.pi fun _ : E => B).indicator
    fun x => ENNReal.ofReal (∏ e, J (x e)) * f t fun e => pauliExp (x e)
  have hexpE : Measurable fun (x : E → Fin 3 → ℝ) e => pauliExp (x e) :=
    measurable_pi_iff.mpr fun e => hexp.measurable.comp (measurable_pi_apply e)
  have hBE : MeasurableSet (Set.univ.pi fun _ : E => B) := MeasurableSet.univ_pi fun _ => hBm
  have hGm : ∀ t, Measurable (G t) := fun t => Measurable.indicator
    ((Finset.measurable_prod _ fun e _ => hJc.measurable.comp
      (measurable_pi_apply e)).ennreal_ofReal.mul ((hf t).comp hexpE)) hBE
  have hchart : ∀ t, ∫⁻ U in A, f t U ∂ν = ∫⁻ x, G t x := by
    intro t
    have hBb : volume B ≠ ∞ := by
      have hsub : B ⊆ Metric.closedBall 0 1 := by
        intro y hy
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro a
        have h1 : y a ^ 2 ≤ ∑ a, y a ^ 2 :=
          Finset.single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h2 : y a ^ 2 ≤ 1 := h1.trans (hy.le.trans (pow_le_one₀ hr.le hr1))
        rw [Real.norm_eq_abs]
        exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])
      exact ((measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hJi : Integrable J (volume.restrict B) := by
      refine Measure.integrableOn_of_bounded hBb hJc.aestronglyMeasurable (M := c * (3 / 2)) ?_
      filter_upwards [ae_restrict_mem hBm] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hJ0 y)]
      exact hJB y hy
    have hmap := one_link_chart_map volume (sunHaar 2) pauliExp hexp.measurable J
      (fun y => max (j y) 0) (hj.max continuous_const).measurable c hc.le B hBm V
      (fun y _ => ⟨le_max_right _ _, rfl⟩) (fun F hF => by
        rw [hint F hF]
        congr 1
        refine setLIntegral_congr_fun hBm fun y hy => ?_
        rw [max_eq_left (hB y hy).2.2.1])
    have h := finite_product_chart_lintegral (ι := E) volume (sunHaar 2) pauliExp hexp.measurable
      Φ hΦ J hJ0 hJc.measurable B hBm V hJi hmap (fun y hy => (hB y hy).2.1)
      (Set.univ.pi fun _ => B) hBE subset_rfl (f t) (hf t)
    have hset : ((fun (u : E → SUN 2) i => Φ (u i)) ⁻¹' Set.univ.pi fun _ => B) ∩
        Set.univ.pi (fun _ => V) = A :=
      Set.inter_eq_right.mpr fun U hU e _ => hVB _ (hU e trivial)
    rw [hset] at h
    rw [lintegral_indicator hBE]
    exact h
  have hscale : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ n) * ∫⁻ U in A, f t U ∂ν =
      ∫⁻ y, G t (t⁻¹ • y) := by
    intro t ht
    have h1 := Measure.map_addHaar_smul (volume : Measure (E → Fin 3 → ℝ)) (inv_ne_zero ht.ne')
    have h2 : Module.finrank ℝ (E → Fin 3 → ℝ) = n := by
      simp [n, Module.finrank_pi_fintype, mul_comm]
    rw [h2, inv_pow, inv_inv, abs_of_pos (pow_pos ht n)] at h1
    rw [hchart, ← smul_eq_mul, ← lintegral_smul_measure, ← h1,
      lintegral_map (hGm t) (measurable_const_smul t⁻¹)]
  have hnear : Tendsto (fun t => ∫⁻ y, G t (t⁻¹ • y)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal c ^ Fintype.card E * φ y)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun y => ENNReal.ofReal ((c * (3 / 2)) ^ Fintype.card E * |C| *
        Real.exp (-(η / 12 * algSq y)))) (Eventually.of_forall fun t =>
          (hGm t).comp (measurable_const_smul t⁻¹)) ?_
      (lintegral_exp_neg_algSq_lt_top (by positivity) _).ne ?_
    · filter_upwards [hbound, eventually_gt_atTop 0] with t ht ht0
      refine Eventually.of_forall fun y => ?_
      by_cases hy : t⁻¹ • y ∈ Set.univ.pi fun _ : E => B
      · have hyB : ∀ e, t⁻¹ • y e ∈ B := fun e => hy e trivial
        simp only [G, Set.indicator_of_mem hy]
        have h1 : ∏ e, J ((t⁻¹ • y) e) ≤ (c * (3 / 2)) ^ Fintype.card E := by
          refine (Finset.prod_le_prod₀ (fun e _ => hJ0 _) fun e _ => hJB _ (hyB e)).trans_eq ?_
          rw [Finset.prod_const, Finset.card_univ]
        have h2 : η / 12 * algSq y ≤ η * t ^ 2 * devSq fun e => pauliExp ((t⁻¹ • y) e) := by
          have h3 : ∀ e, ∑ a, y e a ^ 2 ≤ 12 * (t ^ 2 * sd (pauliExp ((t⁻¹ • y) e)) 1 ^ 2) := by
            intro e
            have h4 := sum_sq_le_sd_pauliExp (y := t⁻¹ • y e)
              ((hyB e).le.trans (pow_le_one₀ hr.le hr1))
            have h5 : ∑ a, y e a ^ 2 = t ^ 2 * ∑ a, (t⁻¹ • y e) a ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Pi.smul_apply, smul_eq_mul]
              field_simp
            rw [h5]
            have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
            refine h6.trans_eq ?_
            rw [Pi.smul_apply]
            ring
          have h7 : algSq y ≤ 12 * (t ^ 2 * devSq fun e => pauliExp ((t⁻¹ • y) e)) := by
            unfold algSq devSq
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun e _ => h3 e
          have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ η / 12 by positivity)
          refine h8.trans_eq ?_
          ring
        calc ENNReal.ofReal (∏ e, J ((t⁻¹ • y) e)) * f t (fun e => pauliExp ((t⁻¹ • y) e))
            ≤ ENNReal.ofReal ((c * (3 / 2)) ^ Fintype.card E) *
                ENNReal.ofReal (|C| * Real.exp (-(η / 12 * algSq y))) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal h1)
                ((ht _).trans (ENNReal.ofReal_le_ofReal ?_))
              exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr (neg_le_neg h2))
                (Real.exp_nonneg _) (abs_nonneg _)
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      · simp only [G, Set.indicator_of_notMem hy]
        exact zero_le
    · refine Eventually.of_forall fun y => ?_
      have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hsm : ∀ e, Tendsto (fun t : ℝ => t⁻¹ • y e) atTop (𝓝 0) := fun e => by
        have h := hinv.smul_const (y e)
        rwa [zero_smul] at h
      have hBo : B ∈ 𝓝 (0 : Fin 3 → ℝ) := by
        refine (isOpen_lt (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
          continuous_const).mem_nhds ?_
        simpa using pow_pos hr 2
      have hev : ∀ᶠ t : ℝ in atTop, t⁻¹ • y ∈ Set.univ.pi fun _ : E => B := by
        have h := eventually_all.mpr fun e => (hsm e).eventually hBo
        filter_upwards [h] with t ht e _ using ht e
      have hJlim : Tendsto (fun t : ℝ => ENNReal.ofReal (∏ e, J (t⁻¹ • y e))) atTop
          (𝓝 (ENNReal.ofReal c ^ Fintype.card E)) := by
        have h1 : Tendsto (fun t : ℝ => ∏ e, J (t⁻¹ • y e)) atTop (𝓝 (∏ _e : E, J 0)) :=
          tendsto_finsetProd _ fun e _ => (hJc.tendsto 0).comp (hsm e)
        have h2 : (∏ _e : E, J 0) = c ^ Fintype.card E := by
          rw [Finset.prod_const, Finset.card_univ]
          simp [J, hj0]
        rw [h2] at h1
        have h3 := ENNReal.tendsto_ofReal h1
        rwa [ENNReal.ofReal_pow hc.le] at h3
      have hne0 : ENNReal.ofReal c ^ Fintype.card E ≠ 0 := pow_ne_zero _ (by simpa using hc)
      have hnetop : ENNReal.ofReal c ^ Fintype.card E ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      refine (ENNReal.Tendsto.mul hJlim (Or.inl hne0) (hlim y) (Or.inr hnetop)).congr' ?_
      filter_upwards [hev] with t ht
      simp only [G, Set.indicator_of_mem ht]
      rfl
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hnear
  have hsum := hnear.add hfar
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← hscale t ht, ← mul_add, lintegral_add_compl _ hAm]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
