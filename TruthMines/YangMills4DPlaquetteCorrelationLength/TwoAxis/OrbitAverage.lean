module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.Flatness
import TruthMines.Core.MeasureTheory.GaugeTheory.GaugeTransform

/-!
# Averaging over the symmetries of the twisted action

A weight concentrated near `flatField` is averaged over gauge transformations and over the center
transformations in the long directions.  Integrals of invariant functions are then rewritten as
integrals concentrated near `flatField`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

theorem continuous_entry (i j : Fin 2) : Continuous fun U : SUN 2 => U.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_sd : Continuous fun p : SUN 2 × SUN 2 => sd p.1 p.2 := by
  have h : ∀ i j, Continuous fun p : SUN 2 × SUN 2 => ‖(p.1.1 - p.2.1) i j‖ ^ 2 := fun i j =>
    ((((continuous_entry i j).comp continuous_fst).sub
      ((continuous_entry i j).comp continuous_snd)).norm).pow 2
  have h1 : (fun p : SUN 2 × SUN 2 => sd p.1 p.2) = fun p => √(‖(p.1.1 - p.2.1) 0 0‖ ^ 2 +
      ‖(p.1.1 - p.2.1) 0 1‖ ^ 2 + (‖(p.1.1 - p.2.1) 1 0‖ ^ 2 + ‖(p.1.1 - p.2.1) 1 1‖ ^ 2)) := by
    funext p
    rw [sd, hs, hsNormSq_two]
  rw [h1]
  exact Real.continuous_sqrt.comp (((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1)))

theorem lintegral_pos_of_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, 0 < f x) :
    0 < ∫⁻ x, f x ∂μ := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hf).mp h0).exists
  exact (h x).ne' hx

variable {L : Fin 4 → ℕ}

theorem longCenter_gaugeTransform (z : ZMod 2 × ZMod 2) (g : Site4D L → SUN 2)
    (U : GaugeConfig 2 L) :
    longCenter z (gaugeTransform g U) = gaugeTransform g (longCenter z U) := by
  funext e
  simp only [longCenter, gaugeTransform]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, center_comm]

theorem longCenter_add (z w : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L) :
    longCenter z (longCenter w U) = longCenter (z + w) U := by
  funext e
  simp only [longCenter]
  rw [← mul_assoc, ← center_add]
  congr 2
  split_ifs <;> simp

theorem plaquetteHolonomy_longCenter (z : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L)
    (p : Plaquette4D L) : plaquetteHolonomy (longCenter z U) p = plaquetteHolonomy U p := by
  obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p
  have hne : μ ≠ ν := ne_of_lt hμν
  let c : Site4D L → Fin 4 → ZMod 2 := fun x μ =>
    if μ = 0 ∧ x 0 = -1 then z.1 else if μ = 1 ∧ x 1 = -1 then z.2 else 0
  have hc : ∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν → c (shiftSite x ν) μ = c x μ := by
    intro x μ ν h
    simp only [c]
    have h0 : (μ = 0 ∧ shiftSite x ν 0 = -1) = (μ = 0 ∧ x 0 = -1) := by
      refine propext (and_congr_right fun h0 => ?_)
      rw [shiftSite, Function.update_of_ne (by rw [← h0]; exact h)]
    have h1 : (μ = 1 ∧ shiftSite x ν 1 = -1) = (μ = 1 ∧ x 1 = -1) := by
      refine propext (and_congr_right fun h1 => ?_)
      rw [shiftSite, Function.update_of_ne (by rw [← h1]; exact h)]
    simp only [h0, h1]
  change center (c x μ) * U (x, μ) * (center (c (shiftSite x μ) ν) * U (shiftSite x μ, ν)) *
    (center (c (shiftSite x ν) μ) * U (shiftSite x ν, μ))⁻¹ * (center (c x ν) * U (x, ν))⁻¹ =
      U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹
  rw [hc x μ ν hne, hc x ν μ hne.symm, _root_.mul_inv_rev, _root_.mul_inv_rev, center_inv, center_inv]
  generalize c x μ = a
  generalize c x ν = b
  rcases center_cases a with ha | ha <;> rcases center_cases b with hb | hb <;> rw [ha, hb] <;>
    simp only [one_mul, mul_one, mul_assoc, negOne_comm, negOne_mul_negOne]

variable [∀ μ, NeZero (L μ)]

theorem twistedAction_longCenter (k : ZMod 2) (z : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L) :
    twistedAction k (longCenter z U) = twistedAction k U := by
  simp only [twistedAction, plaquetteHolonomy_longCenter]

/-- Product Haar measure on gauge transformations. -/
noncomputable def siteHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Measure (Site4D L → SUN 2) :=
  Measure.pi fun _ => sunHaar 2

instance : IsProbabilityMeasure (siteHaar L) := by unfold siteHaar; infer_instance

instance : (siteHaar L).IsMulLeftInvariant := by unfold siteHaar; infer_instance

instance : (siteHaar L).IsMulRightInvariant := by unfold siteHaar; infer_instance

theorem measurePreserving_gaugeTransform (g : Site4D L → SUN 2) :
    MeasurePreserving (gaugeTransform g) (configHaar 2 L) (configHaar 2 L) :=
  (measurePreserving_mul_right (configHaar 2 L) fun e : Link4D L => (g (shiftSite e.1 e.2))⁻¹).comp
    (measurePreserving_mul_left (configHaar 2 L) fun e : Link4D L => g e.1)

theorem measurePreserving_longCenter (z : ZMod 2 × ZMod 2) :
    MeasurePreserving (longCenter (L := L) z) (configHaar 2 L) (configHaar 2 L) :=
  measurePreserving_mul_left (configHaar 2 L) fun e : Link4D L =>
    center (if e.2 = 0 ∧ e.1 0 = -1 then z.1 else if e.2 = 1 ∧ e.1 1 = -1 then z.2 else 0)

/-- The squared distance of a field from `flatField`. -/
noncomputable def flatDev (U : GaugeConfig 2 L) : ℝ := ∑ e, sd (U e) (flatField L e) ^ 2

theorem flatDev_nonneg (U : GaugeConfig 2 L) : 0 ≤ flatDev U :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sd_sq_le_flatDev (U : GaugeConfig 2 L) (e : Link4D L) :
    sd (U e) (flatField L e) ^ 2 ≤ flatDev U :=
  Finset.single_le_sum (f := fun e => sd (U e) (flatField L e) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ e)

theorem continuous_flatDev : Continuous (flatDev (L := L)) := by
  refine continuous_finsetSum _ fun e _ => ?_
  have h : Continuous fun U : GaugeConfig 2 L => (U e, flatField L e) :=
    (continuous_apply e).prodMk continuous_const
  exact (continuous_sd.comp h).pow 2

/-- A Gaussian weight around `flatField`. -/
noncomputable def bump (κ : ℝ) (U : GaugeConfig 2 L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(κ * flatDev U)))

theorem bump_pos (κ : ℝ) (U : GaugeConfig 2 L) : 0 < bump κ U :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem measurable_bump (κ : ℝ) : Measurable (bump (L := L) κ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_flatDev).neg).measurable.ennreal_ofReal

/-- The average of `bump κ` over the symmetries. -/
noncomputable def orbitWeight (κ : ℝ) (U : GaugeConfig 2 L) : ℝ≥0∞ :=
  ∑ z : ZMod 2 × ZMod 2, ∫⁻ g, bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L)

omit [∀ μ, NeZero (L μ)] in
theorem continuous_longCenter (z : ZMod 2 × ZMod 2) : Continuous (longCenter (L := L) z) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem measurable_bump_orbit (κ : ℝ) (z : ZMod 2 × ZMod 2) :
    Measurable fun p : GaugeConfig 2 L × (Site4D L → SUN 2) =>
      bump κ (longCenter z (gaugeTransform p.2 p.1)) := by
  have h := continuous_gaugeTransform_joint (N := 2) (L := L)
  have h1 : Continuous fun p : GaugeConfig 2 L × (Site4D L → SUN 2) => gaugeTransform p.2 p.1 :=
    h.comp continuous_swap
  exact (measurable_bump κ).comp ((continuous_longCenter z).comp h1).measurable

theorem measurable_bump_gauge (κ : ℝ) (z : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L) :
    Measurable fun g => bump κ (longCenter z (gaugeTransform g U)) := by
  have h : Continuous fun g : Site4D L → SUN 2 => gaugeTransform g U :=
    continuous_pi fun e => ((continuous_apply e.1).mul continuous_const).mul
      (continuous_apply (shiftSite e.1 e.2)).inv
  have h1 : Continuous fun g : Site4D L → SUN 2 => longCenter z (gaugeTransform g U) :=
    (continuous_longCenter z).comp h
  exact (measurable_bump κ).comp h1.measurable

theorem measurable_orbitWeight (κ : ℝ) : Measurable (orbitWeight (L := L) κ) :=
  Finset.measurable_sum _ fun z _ => (measurable_bump_orbit κ z).lintegral_prod_right'

theorem orbitWeight_pos (κ : ℝ) (U : GaugeConfig 2 L) : 0 < orbitWeight κ U := by
  have h1 : ∀ z : ZMod 2 × ZMod 2,
      0 < ∫⁻ g, bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L) :=
    fun z => lintegral_pos_of_pos _ (measurable_bump_gauge κ z U) fun g => bump_pos κ _
  exact (h1 0).trans_le (Finset.single_le_sum
    (f := fun z => ∫⁻ g, bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L))
    (fun _ _ => zero_le) (Finset.mem_univ 0))

theorem orbitWeight_ne_top {κ : ℝ} (hκ : 0 ≤ κ) (U : GaugeConfig 2 L) : orbitWeight κ U ≠ ∞ := by
  refine (ENNReal.sum_lt_top.mpr fun z _ => ?_).ne
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun g => ?_) (by simp)
  refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (mul_nonneg hκ (flatDev_nonneg _))

theorem orbitWeight_gaugeTransform (κ : ℝ) (h : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    orbitWeight κ (gaugeTransform h U) = orbitWeight κ U := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← gaugeTransform_mul]
  exact lintegral_mul_right_eq_self (μ := siteHaar L)
    (fun g => bump κ (longCenter z (gaugeTransform g U))) h

theorem orbitWeight_longCenter (κ : ℝ) (w : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L) :
    orbitWeight κ (longCenter w U) = orbitWeight κ U := by
  unfold orbitWeight
  simp only [← longCenter_gaugeTransform, longCenter_add]
  exact Equiv.sum_comp (Equiv.addRight w)
    fun z => ∫⁻ g, bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L)

/-- Integrals of invariant functions, rewritten with the weight `bump κ`. -/
theorem lintegral_eq_orbitWeight {F : GaugeConfig 2 L → ℝ≥0∞} (hF : Measurable F)
    (hg : ∀ g U, F (gaugeTransform g U) = F U) (hz : ∀ z U, F (longCenter z U) = F U)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫⁻ U, F U ∂(configHaar 2 L) =
      4 * ∫⁻ U, F U / orbitWeight κ U * bump κ U ∂(configHaar 2 L) := by
  let H : GaugeConfig 2 L → ℝ≥0∞ := fun U => F U / orbitWeight κ U
  have hH : Measurable H := hF.div (measurable_orbitWeight κ)
  have hJ : ∀ z : ZMod 2 × ZMod 2, Measurable fun p : GaugeConfig 2 L × (Site4D L → SUN 2) =>
      H p.1 * bump κ (longCenter z (gaugeTransform p.2 p.1)) := fun z =>
    (hH.comp measurable_fst).mul (measurable_bump_orbit κ z)
  have h1 : ∀ U, F U = ∑ z : ZMod 2 × ZMod 2,
      ∫⁻ g, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L) := by
    intro U
    have h2 : ∀ z : ZMod 2 × ZMod 2,
        ∫⁻ g, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L) =
          H U * ∫⁻ g, bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L) := fun z =>
      lintegral_const_mul _ (measurable_bump_gauge κ z U)
    simp only [h2]
    rw [← Finset.mul_sum]
    exact (ENNReal.div_mul_cancel (orbitWeight_pos κ U).ne' (orbitWeight_ne_top hκ U)).symm
  have h3 : ∀ z : ZMod 2 × ZMod 2,
      ∫⁻ U, ∫⁻ g, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L) ∂(configHaar 2 L) =
        ∫⁻ U, H U * bump κ U ∂(configHaar 2 L) := by
    intro z
    rw [lintegral_lintegral_swap (hJ z).aemeasurable]
    have h4 : ∀ g : Site4D L → SUN 2,
        ∫⁻ U, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(configHaar 2 L) =
          ∫⁻ U, H U * bump κ U ∂(configHaar 2 L) := by
      intro g
      have h5 := ((measurePreserving_longCenter (L := L) z).comp
        (measurePreserving_gaugeTransform g)).lintegral_comp (hH.mul (measurable_bump κ))
      refine Eq.trans (lintegral_congr fun U => ?_) h5
      simp only [H, Pi.mul_apply, Function.comp_apply]
      rw [hz, hg, orbitWeight_longCenter, orbitWeight_gaugeTransform]
    simp only [h4, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ U, F U ∂(configHaar 2 L)
      = ∫⁻ U, ∑ z : ZMod 2 × ZMod 2,
          ∫⁻ g, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L)
            ∂(configHaar 2 L) := lintegral_congr h1
    _ = ∑ z : ZMod 2 × ZMod 2, ∫⁻ U,
          ∫⁻ g, H U * bump κ (longCenter z (gaugeTransform g U)) ∂(siteHaar L)
            ∂(configHaar 2 L) :=
        lintegral_finsetSum _ fun z _ => (hJ z).lintegral_prod_right'
    _ = 4 * ∫⁻ U, H U * bump κ U ∂(configHaar 2 L) := by
        rw [Finset.sum_congr rfl fun z _ => h3 z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
