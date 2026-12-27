/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Tail control for the symmetric-square residue

For degree two the zeta factor in the denominator of the completed-zeta
quotient cancels in the weighted modulus. The resulting exponential tail
bound uses only upper bounds for zeta on the line, rather than a global
lower bound for its modulus.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem Gamma_half_norm_sq (y : ℝ) :
    ‖Complex.Gamma (1/2 + I*(y : ℂ))‖^2 = Real.pi / Real.cosh (Real.pi*y) := by
  let z : ℂ := 1/2+I*(y : ℂ)
  have hz : 1-z = conj z := by
    apply Complex.ext <;> simp [z,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> norm_num
  have hsin : Complex.sin ((Real.pi : ℂ)*z) =
      (Real.cosh (Real.pi*y) : ℂ) := by
    rw [show (Real.pi : ℂ)*z = ((Real.pi*y : ℝ) : ℂ)*I + (Real.pi : ℂ)/2 by
      unfold z; push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
      ← Complex.ofReal_cosh]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [hz,Complex.Gamma_conj,hsin,← Complex.ofReal_div,Complex.mul_conj] at h
  simpa only [Complex.ofReal_inj, Complex.normSq_eq_norm_sq, z] using h

private theorem GammaR_one_imag_norm_sq (y : ℝ) :
    ‖Gammaℝ (1+I*(y : ℂ))‖^2 = 1 / Real.cosh (Real.pi * y / 2) := by
  rw [Gammaℝ_def, norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  rw [show (-(1+I*(y : ℂ))/2).re = -(1:ℝ)/2 by
    simp [Complex.div_re,Complex.normSq_apply] <;> ring,
    show (1+I*(y : ℂ))/2 = 1/2+I*((y/2 : ℝ) : ℂ) by push_cast; ring,
    Gamma_half_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  have hp := Real.pi_pos.ne'
  rw [show (-(1:ℝ)/2)*((2:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  ring_nf
  field_simp [hp]

private theorem xi_one_imag_norm_sq {y : ℝ} (hy : y ≠ 0) :
    ‖xiEntire (1+I*(y : ℂ))‖^2 =
      y^2*(1+y^2) / Real.cosh (Real.pi*y/2) * ‖riemannZeta (1+I*(y : ℂ))‖^2 := by
  let s : ℂ := 1+I*(y : ℂ)
  have hs1 : s ≠ 1 := by intro h; apply hy; simpa [s] using congrArg Complex.im h
  have hs : 0 < s.re := by simp [s]
  have hsn : ‖s‖^2 = 1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hys : ‖1-s‖^2 = y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  change ‖xiEntire s‖^2 = _
  rw [xiEntire_eq_mul_riemannZeta_of_re_pos hs hs1, norm_mul,norm_mul,norm_mul,
    mul_pow,mul_pow,mul_pow,hsn,hys]
  change (1+y^2)*y^2 * ‖Gammaℝ (1+I*(y : ℂ))‖^2 *
      ‖riemannZeta (1+I*(y : ℂ))‖^2 = _
  rw [GammaR_one_imag_norm_sq]
  ring

private theorem cosh_ratio_le {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x / Real.cosh (2*x) ≤ 2*Real.exp (-x) := by
  have h₁ : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  have h₂ : Real.exp (2*x)/2 ≤ Real.cosh (2*x) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(2*x))]
  calc Real.cosh x / Real.cosh (2*x) ≤ Real.exp x / Real.cosh (2*x) :=
      div_le_div_of_nonneg_right h₁ ((Real.cosh_pos _).le)
    _ ≤ Real.exp x / (Real.exp (2*x)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
    _ = 2*Real.exp (-x) := by
      rw [two_mul,Real.exp_add,Real.exp_neg]
      field_simp [Real.exp_ne_zero] <;> ring

private theorem E_unit_norm_le_scaled_U {κ : ℕ} (hκ : 2 ≤ κ) (t : ℝ) :
    ((κ : ℝ)-1/2) * ‖E_unit κ (I*(t : ℂ))‖ ≤ ‖U_mellin (I*(t : ℂ))‖ := by
  let a : ℝ := (κ : ℝ)-1/2
  have ha : 0<a := by
    have h : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    dsimp [a]; linarith
  have hnorm (m : ℕ) (hm : m ∈ Finset.Ico 2 κ) :
      ‖((((m : ℝ)-1/2 : ℝ) : ℂ) - I*(t : ℂ)) /
        ((((m : ℝ)-1/2 : ℝ) : ℂ) + I*(t : ℂ))‖ = 1 := by
    have hma : 0 < (m : ℝ)-1/2 := by
      have h : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      linarith
    have hn : ((((m : ℝ)-1/2 : ℝ) : ℂ) + I*(t : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hn)]
    rw [← norm_conj]
    congr 1
    simp [map_sub,map_mul,Complex.conj_I,map_ofNat]
  unfold E_unit
  rw [norm_mul,norm_div,norm_prod,Finset.prod_eq_one hnorm,mul_one]
  have hden : a ≤ ‖(a : ℂ)+I*(t : ℂ)‖ := by
    exact (show a = ((a : ℂ)+I*(t : ℂ)).re by simp).le.trans (Complex.re_le_norm _)
  -- This is just the elementary positive-denominator inequality.
  change a * (‖U_mellin (I*(t : ℂ))‖ / ‖(a : ℂ)+I*(t : ℂ)‖) ≤ _
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (ha.trans_le hden)).mpr
  calc a*‖U_mellin (I*(t : ℂ))‖ ≤ ‖(a : ℂ)+I*(t : ℂ)‖*‖U_mellin (I*(t : ℂ))‖ :=
      mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The weight-independent exponential estimate after cancellation of one
zeta factor. It applies to actual kernels, not to a surrogate for them. -/
theorem weighted_U_tail_bound {t : ℝ} (ht : 0 < t) :
    ‖U_mellin (I*(t : ℂ))‖ * ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2 ≤
      6*Real.exp (-(Real.pi/2)*t) *
        ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ *
        ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ := by
  let Z₂ := ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖
  let Z₄ := ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖
  let X := ‖U_mellin (I*(t : ℂ))‖
  have hZ₂ : 0<Z₂ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))
  have hZ₄ : 0≤Z₄ := norm_nonneg _
  have hX : 0≤X := norm_nonneg _
  have heq : X * ‖xiEntire (1+I*((2*t : ℝ) : ℂ))‖ =
      ‖xiEntire (1+I*((4*t : ℝ) : ℂ))‖ := by
    have hne : xiEntire (1+I*((2*t : ℝ) : ℂ)) ≠ 0 :=
      xiEntire_ne_zero_of_one_le_re (by simp)
    have h1 : xiEntire (4*(I*(t : ℂ))) = conj (xiEntire (1+I*((4*t : ℝ) : ℂ))) := by
      rw [← xiEntire_conj,← xiEntire_one_sub]
      congr 1
      push_cast
      simp [map_add,map_mul,Complex.conj_I,map_ofNat]
      ring
    dsimp [X,U_mellin]
    rw [show (1+2*(I*(t : ℂ))) = 1+I*((2*t : ℝ) : ℂ) by push_cast; ring,
      h1,norm_div,norm_conj,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  have hs := congrArg (fun x : ℝ => x^2) heq
  rw [mul_pow,xi_one_imag_norm_sq (by linarith : 2*t ≠ 0),
    xi_one_imag_norm_sq (by linarith : 4*t ≠ 0)] at hs
  have hc1 := Real.cosh_pos (Real.pi*t)
  have hc2 := Real.cosh_pos (2*(Real.pi*t))
  have hr : X^2*Z₂^2 = 4*(1+16*t^2)/(1+4*t^2) *
      (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t))) * Z₄^2 := by
    change X^2 * ((2*t)^2*(1+(2*t)^2)/Real.cosh (Real.pi*(2*t)/2)*Z₂^2) =
      (4*t)^2*(1+(4*t)^2)/Real.cosh (Real.pi*(4*t)/2)*Z₄^2 at hs
    rw [show Real.pi*(2*t)/2 = Real.pi*t by ring,
      show Real.pi*(4*t)/2 = 2*(Real.pi*t) by ring] at hs
    field_simp [hc1.ne',hc2.ne'] at hs ⊢
    nlinarith [mul_pos ht hc1,mul_pos ht hc2]
  have hp : 4*(1+16*t^2)/(1+4*t^2) ≤ 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hc := cosh_ratio_le (mul_nonneg Real.pi_pos.le ht.le)
  have hratio : 0 ≤ Real.cosh (Real.pi*t) / Real.cosh (2*(Real.pi*t)) := by positivity
  have hB := calc
    X^2*Z₂^2 = 4*(1+16*t^2)/(1+4*t^2) *
        (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t))) * Z₄^2 := hr
    _ ≤ 16*(2*Real.exp (-(Real.pi*t)))*Z₄^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hp hc hratio (by norm_num)) (by positivity)
  have hsq : (X*Z₂^2)^2 ≤ (6*Real.exp (-(Real.pi/2)*t)*Z₄*Z₂)^2 := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul]
    rw [show ((2:ℕ):ℝ)* (-(Real.pi/2)*t) = -(Real.pi*t) by push_cast; ring]
    have h' := mul_le_mul_of_nonneg_right hB (sq_nonneg Z₂)
    nlinarith [mul_nonneg (Real.exp_pos (-(Real.pi*t))).le (mul_nonneg (sq_nonneg Z₄) (sq_nonneg Z₂))]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private theorem log_one_add_four_le_half {t : ℝ} (ht : 8 ≤ t) :
    Real.log (1+4*t) ≤ t/2 := by
  have h₄₀ : (33:ℝ) ≤ (27/10:ℝ)^4 := by norm_num
  have h₄ : (33:ℝ) ≤ Real.exp 4 := by
    calc (33:ℝ) ≤ (27/10:ℝ)^4 := h₄₀
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h := Real.add_one_le_exp (t/2-4)
  have he : Real.exp (t/2) = Real.exp 4 * Real.exp (t/2-4) := by
    rw [← Real.exp_add]; congr 1; ring
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  rw [he]
  calc 1+4*t ≤ 33*(1+(t/2-4)) := by linarith
    _ ≤ Real.exp 4 * Real.exp (t/2-4) :=
      mul_le_mul h₄ (by linarith) (by linarith) (Real.exp_pos _).le

/-- An explicit upper bound, uniform over all weights, on the weighted
elliptic contribution beyond height eight. -/
theorem weighted_E_unit_tail_pointwise {κ : ℕ} (hκ : 2 ≤ κ) {t : ℝ} (ht : 8 ≤ t) :
    ((κ : ℝ)-1/2) * ‖E_unit κ (I*(t : ℂ))‖ *
      ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2 ≤
      (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t) := by
  have ht0 : 0<t := by linarith
  have h₂ := norm_riemannZeta_one_add_le_log (ε := 0) (y := 2*t)
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h₄ := norm_riemannZeta_one_add_le_log (ε := 0) (y := 4*t)
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hlog := log_one_add_four_le_half ht
  have h₂' : ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ ≤ (15/4:ℝ)*t := by
    simp only [ofReal_zero,add_zero, abs_of_nonneg (by positivity : (0:ℝ)≤2*t)] at h₂
    have h := Real.log_le_log (by linarith : (0:ℝ)<1+2*t)
      (show 1+2*t ≤ 1+4*t by linarith)
    linarith
  have h₄' : ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ ≤ (15/4:ℝ)*t := by
    simp only [ofReal_zero,add_zero, abs_of_nonneg (by positivity : (0:ℝ)≤4*t)] at h₄
    linarith
  have he : Real.exp (-(Real.pi/2)*t) ≤ Real.exp (-(3/2:ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_d2]
  have h := mul_le_mul_of_nonneg_right (E_unit_norm_le_scaled_U hκ t) (by positivity :
    0 ≤ ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2)
  refine h.trans ((weighted_U_tail_bound ht0).trans ?_)
  calc
    6*Real.exp (-(Real.pi/2)*t) *
      ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ *
      ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ ≤
      6*Real.exp (-(3/2:ℝ)*t)*((15/4:ℝ)*t)*((15/4:ℝ)*t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)) (norm_nonneg _) |>.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h₄' (by positivity)) h₂' (norm_nonneg _) (by positivity))
    _ = (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t) := by ring

private def tailMajorantPrimitive (t : ℝ) : ℝ :=
  -(2/3*t^2+8/9*t+16/27)*Real.exp (-(3/2:ℝ)*t)

private theorem tailMajorantPrimitive_deriv (t : ℝ) :
    HasDerivAt tailMajorantPrimitive (t^2*Real.exp (-(3/2:ℝ)*t)) t := by
  unfold tailMajorantPrimitive
  have h₁ := (((hasDerivAt_id t).pow 2).const_mul (2/3:ℝ)).add
    ((hasDerivAt_id t).const_mul (8/9:ℝ))
  have h₂ := ((hasDerivAt_id t).const_mul (-(3/2:ℝ))).exp
  convert ((h₁.add_const (16/27:ℝ)).neg).mul h₂ using 1
  · rfl
  · simp
    ring

private theorem tailMajorantPrimitive_tendsto :
    Tendsto tailMajorantPrimitive atTop (𝓝 0) := by
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (3/2) (by norm_num)
  have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (3/2) (by norm_num)
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (3/2) (by norm_num)
  rw [show (fun x : ℝ => x^((2:ℝ))*Real.exp (-(3/2:ℝ)*x)) =
      (fun x : ℝ => x^(2:ℕ)*Real.exp (-(3/2:ℝ)*x)) by funext x; rw [Real.rpow_two]] at h₂
  simp only [Real.rpow_one,Real.rpow_zero,one_mul] at h₁ h₀
  have h := ((h₂.const_mul (2/3:ℝ)).add (h₁.const_mul (8/9:ℝ))).add
    (h₀.const_mul (16/27:ℝ)) |>.neg
  convert h using 1
  · funext x
    unfold tailMajorantPrimitive
    ring
  · norm_num

/-- Explicit integral of the elementary positive tail majorant. -/
theorem tail_majorant_integrable_and_small :
    IntegrableOn (fun t : ℝ => (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) (Ioi 8) ∧
    (∫ t in Ioi (8:ℝ), (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) < 1/25 := by
  have hd : ∀ t ∈ Ici (8:ℝ),
      HasDerivAt tailMajorantPrimitive (t^2*Real.exp (-(3/2:ℝ)*t)) t :=
    fun t _ => tailMajorantPrimitive_deriv t
  have hpos : ∀ t ∈ Ioi (8:ℝ), 0 ≤ t^2*Real.exp (-(3/2:ℝ)*t) :=
    fun _ _ => by positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos tailMajorantPrimitive_tendsto
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos tailMajorantPrimitive_tendsto
  refine ⟨?_,?_⟩
  · change Integrable _ (volume.restrict (Ioi (8:ℝ)))
    simpa [mul_assoc] using hi.const_mul (675/8:ℝ)
  have h_eq : (fun t : ℝ => (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) =
      fun t => (675/8:ℝ)*(t^2*Real.exp (-(3/2:ℝ)*t)) := by funext t; ring
  rw [h_eq,integral_const_mul,he,tailMajorantPrimitive]
  norm_num
  have hexp : (150000:ℝ) < Real.exp 12 := by
    calc (150000:ℝ) < (27/10:ℝ)^12 := by norm_num
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  have h := (inv_lt_inv₀ (Real.exp_pos 12) (by norm_num : (0:ℝ)<150000)).mpr hexp
  nlinarith

end

end TruthMines.Results.BeyondEndoscopySymPower
