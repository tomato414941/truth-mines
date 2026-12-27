/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanBounds
public import Mathlib.Analysis.Complex.Trigonometric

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
      div_le_div_of_nonneg_right h₁ (Real.cosh_nonneg _)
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
  exact (div_le_iff₀ (ha.trans_le hden)).mpr
    (mul_le_mul_of_nonneg_right hden (norm_nonneg _))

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

end

end TruthMines.Results.BeyondEndoscopySymPower
