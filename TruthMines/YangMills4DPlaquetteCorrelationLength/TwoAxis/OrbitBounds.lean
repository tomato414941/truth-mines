module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.OrbitAverage
import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar

/-!
# Quadratic bounds along the symmetry orbit of the flat field

The twisted action controls the squared distance to the orbit of `flatField`, a symmetry that maps
a field near `flatField` to another such field is close to the identity up to the global center,
and the averaged weight `orbitWeight` is bounded from below by the distance to `flatField`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The constant relating the squared distance to the orbit of `flatField` to the action. -/
noncomputable def coercivity (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : ℝ :=
  Fintype.card (Link4D L) * (92 * scale L) ^ 2

theorem coercivity_pos : 0 < coercivity L := by
  have h := one_le_scale (L := L)
  have h1 : 0 < Fintype.card (Link4D L) := Fintype.card_pos
  unfold coercivity
  positivity

theorem exists_flatDev_le (U : GaugeConfig 2 L) : ∃ (g : Site4D L → SUN 2) (z : ZMod 2 × ZMod 2),
    flatDev (longCenter z (gaugeTransform g U)) ≤ coercivity L * twistedAction 0 U := by
  have hS := twistedAction_nonneg 0 U
  obtain ⟨g, z, h⟩ := (nearlyFlat_of_action 0 U).exists_near_flatField (by positivity)
  refine ⟨g, z, ?_⟩
  have h1 : ∀ e, sd (longCenter z (gaugeTransform g U) e) (flatField L e) ^ 2 ≤
      (92 * scale L) ^ 2 * twistedAction 0 U := by
    intro e
    refine (pow_le_pow_left₀ (sd_nonneg _ _) (h e) 2).trans_eq ?_
    rw [show 46 * (scale L * (2 * √(twistedAction 0 U))) = 92 * scale L * √(twistedAction 0 U) by
      ring, mul_pow, Real.sq_sqrt hS]
  refine (Finset.sum_le_sum fun e _ => h1 e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, coercivity]
  ring

theorem one_le_twistedAction_one (U : GaugeConfig 2 L) :
    1 ≤ (370 * scale L) ^ 2 * twistedAction 1 U := by
  have hS := twistedAction_nonneg 1 U
  have h := (nearlyFlat_of_action 1 U).one_le (by positivity)
  have h1 : 1 ≤ 370 * scale L * √(twistedAction 1 U) := by linarith
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ (370 * scale L * √(twistedAction 1 U)) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hS]

theorem sd_flat_le_sqrt (U : GaugeConfig 2 L) (e : Link4D L) :
    sd (U e) (flatField L e) ≤ √(flatDev U) :=
  Real.le_sqrt_of_sq_le (sd_sq_le_flatDev U e)

theorem sq_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (√a + √b) ^ 2 ≤ 2 * (a + b) := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]

/-- A symmetry that maps a field near `flatField` to another one almost fixes `flatField`. -/
theorem sd_symmetry_flatField_le (z : ZMod 2 × ZMod 2) (g : Site4D L → SUN 2)
    (U : GaugeConfig 2 L) (e : Link4D L) :
    sd (longCenter z (gaugeTransform g (flatField L)) e) (flatField L e) ≤
      √(flatDev (longCenter z (gaugeTransform g U))) + √(flatDev U) := by
  have h1 := sd_flat_le_sqrt (longCenter z (gaugeTransform g U)) e
  have h2 := sd_flat_le_sqrt U e
  have h3 : sd (longCenter z (gaugeTransform g (flatField L)) e)
      (longCenter z (gaugeTransform g U) e) = sd (flatField L e) (U e) := by
    simp only [longCenter, gaugeTransform]
    rw [sd_mul_left, sd_mul_right, sd_mul_left]
  rw [sd_comm (flatField L e)] at h3
  linarith [sd_triangle (longCenter z (gaugeTransform g (flatField L)) e)
    (longCenter z (gaugeTransform g U) e) (flatField L e)]

section Stabilizer

variable {z : ZMod 2 × ZMod 2} {g : Site4D L → SUN 2} {ε : ℝ}

theorem stabilizer_near_const (hε : 0 ≤ ε) (h : ∀ e : Link4D L,
    sd (longCenter z (gaugeTransform g (flatField L)) e) (flatField L e) ≤ ε) (x : Site4D L) :
    sd (g x) (g 0) ≤ 4 * (extent L * ε) := by
  have key : ∀ (x : Site4D L) (ν : Fin 4),
      sd (g x) (g (Function.update x ν 0)) ≤ extent L * ε := by
    intro x ν
    refine line_near g x ν hε fun c hc => ?_
    set y := Function.update x ν c with hy
    have hyν : y ν ≠ -1 := by rw [hy, Function.update_self]; exact hc
    have h1 := h (y, ν)
    have h2 : longCenter z (gaugeTransform g (flatField L)) (y, ν) =
        g y * (g (shiftSite y ν))⁻¹ := by
      have e1 : (if ν = 0 ∧ y 0 = -1 then z.1 else if ν = 1 ∧ y 1 = -1 then z.2 else 0) = 0 := by
        rw [ite_eq_right, ite_eq_right]
        · rintro ⟨rfl, h⟩; exact hyν h
        · rintro ⟨rfl, h⟩; exact hyν h
      simp only [longCenter, gaugeTransform, flatField, e1, ite_eq_right hyν, center_zero, one_mul,
        mul_one]
    rw [h2] at h1
    have h3 : flatField L (y, ν) = 1 := ite_eq_right hyν
    rw [h3, ← sd_mul_right _ _ (g (shiftSite y ν)), inv_mul_cancel_right, one_mul] at h1
    rwa [sd_comm]
  have e0 : Function.update (Function.update (Function.update (Function.update x 0 0) 1 0) 2 0)
      3 0 = 0 := by
    have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
    funext ν
    rcases hcases ν with rfl | rfl | rfl | rfl <;> simp
  have h1 := key x 0
  have h2 := key (Function.update x 0 0) 1
  have h3 := key (Function.update (Function.update x 0 0) 1 0) 2
  have h4 := key (Function.update (Function.update (Function.update x 0 0) 1 0) 2 0) 3
  rw [e0] at h4
  linarith [sd_triangle (g x) (g (Function.update x 0 0)) (g 0),
    sd_triangle (g (Function.update x 0 0)) (g (Function.update (Function.update x 0 0) 1 0)) (g 0),
    sd_triangle (g (Function.update (Function.update x 0 0) 1 0))
      (g (Function.update (Function.update (Function.update x 0 0) 1 0) 2 0)) (g 0)]

omit [∀ μ, NeZero (L μ)] in
theorem shiftSite_seamSite (μ : Fin 4) : shiftSite (seamSite (L := L) μ) μ = 0 := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite, seamSite]
  · simp [shiftSite, seamSite, h]

omit [∀ μ, NeZero (L μ)] in
theorem seamSite_self (μ : Fin 4) : seamSite (L := L) μ μ = -1 := by simp [seamSite]

theorem stabilizer_seam (hε : 0 ≤ ε) (h : ∀ e : Link4D L,
    sd (longCenter z (gaugeTransform g (flatField L)) e) (flatField L e) ≤ ε) (μ : Fin 4) :
    sd (center ((![z.1, z.2, 0, 0] : Fin 4 → ZMod 2) μ) * (g 0 *
      (![1, 1, qI, qJ] : Fin 4 → SUN 2) μ)) ((![1, 1, qI, qJ] : Fin 4 → SUN 2) μ * g 0) ≤
        5 * (extent L * ε) := by
  have h1 := h (seamSite μ, μ)
  have h2 : longCenter z (gaugeTransform g (flatField L)) (seamSite μ, μ) =
      center ((![z.1, z.2, 0, 0] : Fin 4 → ZMod 2) μ) * (g (seamSite μ) *
        (![1, 1, qI, qJ] : Fin 4 → SUN 2) μ * (g 0)⁻¹) := by
    have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
    have h3 : flatField L (seamSite μ, μ) = (![1, 1, qI, qJ] : Fin 4 → SUN 2) μ :=
      ite_eq_left (seamSite_self μ)
    simp only [longCenter, gaugeTransform]
    rw [h3, shiftSite_seamSite]
    congr 2
    rcases hcases μ with rfl | rfl | rfl | rfl <;> simp [seamSite_self]
  have h3 : flatField L (seamSite μ, μ) = (![1, 1, qI, qJ] : Fin 4 → SUN 2) μ :=
    ite_eq_left (seamSite_self μ)
  rw [h2, h3] at h1
  generalize (![1, 1, qI, qJ] : Fin 4 → SUN 2) μ = q at h1 ⊢
  generalize center ((![z.1, z.2, 0, 0] : Fin 4 → ZMod 2) μ) = c at h1 ⊢
  rw [← sd_mul_right _ _ (g 0), mul_assoc c, inv_mul_cancel_right] at h1
  have h4 := stabilizer_near_const hε h (seamSite μ)
  have h5 : sd (c * (g 0 * q)) (c * (g (seamSite μ) * q)) = sd (g (seamSite μ)) (g 0) := by
    rw [sd_mul_left, sd_mul_right, sd_comm]
  have h6 : ε ≤ extent L * ε := le_mul_of_one_le_left hε one_le_extent
  linarith [sd_triangle (c * (g 0 * q)) (c * (g (seamSite μ) * q)) (q * g 0)]

theorem one_le_sd_negOne : (1 : ℝ) ≤ sd negOne 1 := by
  refine abs_le_of_sq_le_sq' ?_ (sd_nonneg _ _) |>.2
  rw [sd_sq_one, negOne_val, Matrix.trace_neg, Matrix.trace_one]
  norm_num

/-- Nontrivial center transformations in the long directions move `flatField` away from its gauge
orbit. -/
theorem one_le_of_stabilizer (hε : 0 ≤ ε) (h : ∀ e : Link4D L,
    sd (longCenter z (gaugeTransform g (flatField L)) e) (flatField L e) ≤ ε) (hz : z ≠ 0) :
    1 ≤ 5 * (extent L * ε) := by
  have h0 := stabilizer_seam hε h 0
  have h1 := stabilizer_seam hε h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h0 h1
  have key : ∀ k : ZMod 2, k ≠ 0 → sd (center k * g 0) (g 0) ≤ 5 * (extent L * ε) →
      1 ≤ 5 * (extent L * ε) := by
    intro k hk hd
    have hk1 : k = 1 := (zmod_two_cases k).resolve_left hk
    have h2 := sd_mul_right (center k) 1 (g 0)
    rw [one_mul] at h2
    rw [h2, hk1, center_one] at hd
    exact one_le_sd_negOne.trans hd
  by_cases hz1 : z.1 = 0
  · exact key z.2 (fun hz2 => hz (Prod.ext hz1 hz2)) h1
  · exact key z.1 hz1 h0

/-- A gauge transformation that almost fixes `flatField` is close to the identity if it is closer
to the identity than to the center element `-1` at the origin. -/
theorem sd_one_le_of_stabilizer (hε : 0 ≤ ε) (h : ∀ e : Link4D L,
    sd (longCenter 0 (gaugeTransform g (flatField L)) e) (flatField L e) ≤ ε)
    (hg : 0 ≤ (g 0).1.trace.re) (x : Site4D L) : sd (g x) 1 ≤ 9 * (extent L * ε) := by
  have h2 := stabilizer_seam hε h 2
  have h3 := stabilizer_seam hε h 3
  simp only [Matrix.cons_val, center_zero, one_mul] at h2 h3
  obtain ⟨w, hw⟩ := exists_center_near h2 h3
  have h4 : sd (g 0) 1 ≤ 5 * (extent L * ε) := by
    rcases zmod_two_cases w with rfl | rfl
    · exact hw
    · refine le_trans ?_ hw
      refine abs_le_of_sq_le_sq' ?_ (sd_nonneg _ _) |>.2
      have h5 : sd (g 0) (center 1) = sd (negOne * g 0) 1 := by
        rw [center_one, ← sd_mul_left negOne, negOne_mul_negOne]
      rw [h5, sd_sq_one, sd_sq_one, negOne_mul_val, Matrix.trace_neg, Complex.neg_re]
      linarith
  linarith [stabilizer_near_const hε h x, sd_triangle (g x) (g 0) 1]

end Stabilizer

/-- The constant in the lower bounds of the distance along the orbit. -/
noncomputable def stabConst (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : ℝ :=
  Fintype.card (Site4D L) * (162 * (extent L : ℝ) ^ 2)

theorem stabConst_ge : 162 * (extent L : ℝ) ^ 2 ≤ stabConst L := by
  have h1 : (1 : ℝ) ≤ Fintype.card (Site4D L) := by exact_mod_cast Fintype.card_pos
  exact le_mul_of_one_le_left (by positivity) h1

theorem stabConst_pos : 0 < stabConst L := by
  have h := one_le_extent (L := L)
  exact lt_of_lt_of_le (by positivity) stabConst_ge

theorem one_le_flatDev_longCenter {z : ZMod 2 × ZMod 2} (hz : z ≠ 0) (g : Site4D L → SUN 2)
    (U : GaugeConfig 2 L) :
    1 ≤ stabConst L * (flatDev (longCenter z (gaugeTransform g U)) + flatDev U) := by
  have h1 := one_le_of_stabilizer (by positivity) (sd_symmetry_flatField_le z g U) hz
  have h2 := sq_sqrt_add_le (flatDev_nonneg (longCenter z (gaugeTransform g U))) (flatDev_nonneg U)
  have h3 := add_nonneg (flatDev_nonneg (longCenter z (gaugeTransform g U))) (flatDev_nonneg U)
  generalize √(flatDev (longCenter z (gaugeTransform g U))) + √(flatDev U) = ε at h1 h2
  generalize flatDev (longCenter z (gaugeTransform g U)) + flatDev U = q at h2 h3 ⊢
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ (5 * (extent L * ε)) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
    _ = 25 * (extent L : ℝ) ^ 2 * ε ^ 2 := by ring
    _ ≤ 25 * (extent L : ℝ) ^ 2 * (2 * q) := by gcongr
    _ ≤ 162 * (extent L : ℝ) ^ 2 * q := by nlinarith [mul_nonneg (sq_nonneg (extent L : ℝ)) h3]
    _ ≤ stabConst L * q := mul_le_mul_of_nonneg_right stabConst_ge h3

theorem sum_sd_one_le_flatDev {g : Site4D L → SUN 2} (hg : 0 ≤ (g 0).1.trace.re)
    (U : GaugeConfig 2 L) :
    ∑ x, sd (g x) 1 ^ 2 ≤
      stabConst L * (flatDev (longCenter 0 (gaugeTransform g U)) + flatDev U) := by
  have h1 := sd_one_le_of_stabilizer (by positivity) (sd_symmetry_flatField_le 0 g U) hg
  have h2 := sq_sqrt_add_le (flatDev_nonneg (longCenter 0 (gaugeTransform g U))) (flatDev_nonneg U)
  generalize √(flatDev (longCenter 0 (gaugeTransform g U))) + √(flatDev U) = ε at h1 h2
  generalize flatDev (longCenter 0 (gaugeTransform g U)) + flatDev U = q at h2 ⊢
  have h3 : ∀ x, sd (g x) 1 ^ 2 ≤ 162 * (extent L : ℝ) ^ 2 * q := fun x =>
    calc sd (g x) 1 ^ 2 ≤ (9 * (extent L * ε)) ^ 2 := pow_le_pow_left₀ (sd_nonneg _ _) (h1 x) 2
      _ = 81 * (extent L : ℝ) ^ 2 * ε ^ 2 := by ring
      _ ≤ 81 * (extent L : ℝ) ^ 2 * (2 * q) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => h3 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stabConst]
  ring

theorem flatDev_gaugeTransform_le {g : Site4D L → SUN 2} {ρ : ℝ} (hg : ∀ x, sd (g x) 1 ≤ ρ)
    (U : GaugeConfig 2 L) :
    flatDev (gaugeTransform g U) ≤ 2 * flatDev U + 8 * Fintype.card (Link4D L) * ρ ^ 2 := by
  have h : ∀ e, sd (gaugeTransform g U e) (flatField L e) ^ 2 ≤
      2 * sd (U e) (flatField L e) ^ 2 + 8 * ρ ^ 2 := by
    intro e
    have h1 : sd (gaugeTransform g U e) (U e) ≤ 2 * ρ := by
      have h2 := sd_mul_mul_le (g e.1 * U e) (U e) (g (shiftSite e.1 e.2))⁻¹ 1
      have h3 := sd_mul_right (g e.1) 1 (U e)
      have h4 := sd_inv (g (shiftSite e.1 e.2)) 1
      rw [one_mul] at h3
      rw [inv_one] at h4
      rw [mul_one, h3, h4] at h2
      exact h2.trans (by linarith [hg e.1, hg (shiftSite e.1 e.2)])
    have h2 := sd_triangle (gaugeTransform g U e) (U e) (flatField L e)
    have h3 := pow_le_pow_left₀ (sd_nonneg _ _) (h2.trans (add_le_add_left h1 _)) 2
    refine h3.trans ?_
    nlinarith [sq_nonneg (2 * ρ - sd (U e) (flatField L e))]
  refine (Finset.sum_le_sum fun e _ => h e).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    flatDev]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem longCenter_zero (U : GaugeConfig 2 L) : longCenter 0 U = U := by
  funext e
  simp [longCenter]

/-- Lower bound of the averaged weight near `flatField`. -/
theorem exists_orbitWeight_ge (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {η : ℝ} (hη : 0 ≤ η) :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧ ∀ t, T ≤ t → ∀ U : GaugeConfig 2 L,
      ENNReal.ofReal (c * Real.exp (-(2 * η * t ^ 2 * flatDev U))) ≤
        ENNReal.ofReal (t ^ (3 * Fintype.card (Site4D L))) * orbitWeight (η * t ^ 2) U := by
  obtain ⟨ρ₀, b, hρ₀, hb, hball⟩ := sunHaar_hsNormSq_ball_ge (N := 2) le_rfl
  let n := Fintype.card (Site4D L)
  let m : ℝ := Fintype.card (Link4D L)
  refine ⟨b ^ n * Real.exp (-(8 * η * m)), ρ₀⁻¹, by positivity, by positivity, ?_⟩
  intro t ht U
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  let B : Set (SUN 2) := {V | hsNormSq (V.1 - 1) ≤ (t⁻¹) ^ 2}
  have hB := hball (inv_pos.mpr ht0) (inv_le_of_inv_le₀ hρ₀ ht)
  have hBsd : ∀ V ∈ B, sd V 1 ≤ t⁻¹ := fun V hV => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [sd, hs_sq]
    exact hV
  have hBm : MeasurableSet B := by
    have h1 : B = {V | sd V 1 ^ 2 ≤ (t⁻¹) ^ 2} := by
      ext V
      simp only [B, Set.mem_ofPred_eq, sd, hs_sq]
      rfl
    rw [h1]
    exact (isClosed_le ((continuous_sd.comp (continuous_id.prodMk continuous_const)).pow 2)
      continuous_const).measurableSet
  let A : Set (Site4D L → SUN 2) := Set.univ.pi fun _ => B
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun _ => hBm
  have hA : ENNReal.ofReal ((b * t⁻¹ ^ 3) ^ n) ≤ siteHaar L A := by
    have h1 : siteHaar L A = (sunHaar 2 B) ^ n := by
      rw [siteHaar, Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    rw [h1, ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left' ?_ n
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hB
  have h1 : ∀ g ∈ A, ENNReal.ofReal (Real.exp (-(2 * η * t ^ 2 * flatDev U + 8 * η * m))) ≤
      bump (η * t ^ 2) (longCenter 0 (gaugeTransform g U)) := by
    intro g hg
    rw [longCenter_zero]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have h2 := flatDev_gaugeTransform_le (fun x => hBsd _ (hg x trivial)) U
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ η * t ^ 2 by positivity)
    refine h3.trans_eq ?_
    simp only [m]
    field_simp
  have h2 : ENNReal.ofReal (Real.exp (-(2 * η * t ^ 2 * flatDev U + 8 * η * m))) * siteHaar L A ≤
      orbitWeight (η * t ^ 2) U := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono (measurable_bump_gauge _ 0 U) h1).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    exact Finset.single_le_sum (f := fun z : ZMod 2 × ZMod 2 =>
      ∫⁻ g, bump (η * t ^ 2) (longCenter z (gaugeTransform g U)) ∂(siteHaar L))
      (fun _ _ => zero_le) (Finset.mem_univ 0)
  refine le_trans ?_ (mul_le_mul_right (le_trans (mul_le_mul_right hA _) h2) _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show -(2 * η * t ^ 2 * flatDev U + 8 * η * m) =
    -(8 * η * m) + -(2 * η * t ^ 2 * flatDev U) by ring, Real.exp_add, pow_mul, mul_pow, inv_pow,
    inv_pow]
  have h3 : (t ^ 3) ^ n ≠ 0 := by positivity
  change _ = (t ^ 3) ^ n * _
  field_simp

/-- On the orbit of a field of small action the averaged weight has a lower bound in terms of the
action. -/
theorem exists_exp_action_le (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {η : ℝ} (hη : 0 ≤ η)
    (hη1 : 2 * η * coercivity L ≤ 1) :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧ ∀ t, T ≤ t → ∀ U : GaugeConfig 2 L,
      ENNReal.ofReal (c * Real.exp (-(t ^ 2 * twistedAction 0 U))) ≤
        ENNReal.ofReal (t ^ (3 * Fintype.card (Site4D L))) * orbitWeight (η * t ^ 2) U := by
  obtain ⟨c, T, hc, hT, h⟩ := exists_orbitWeight_ge L hη
  refine ⟨c, T, hc, hT, fun t ht U => ?_⟩
  obtain ⟨g, z, hgz⟩ := exists_flatDev_le U
  have h1 := h t ht (longCenter z (gaugeTransform g U))
  rw [orbitWeight_longCenter, orbitWeight_gaugeTransform] at h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hc.le
  have h2 := mul_le_mul_of_nonneg_left hgz (show 0 ≤ 2 * η * t ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hη1
    (mul_nonneg (sq_nonneg t) (twistedAction_nonneg 0 U))
  calc _ ≤ _ := h2
    _ = 2 * η * coercivity L * (t ^ 2 * twistedAction 0 U) := by ring
    _ ≤ _ := by rwa [one_mul] at h3

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
