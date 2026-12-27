module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Staples
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radial integration by parts on SU(2) Haar

Exact compact-group Schwinger–Dyson identity for a continuously differentiable
axial test function at every real concentration, including zero.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix

/-- Anti-Hermitian `su(2)` basis matrices `X₀ = quatMatrix2 0 (i/2)`, `X₁ = quatMatrix2 0 (1/2)`,
`X₂ = quatMatrix2 (i/2) 0` satisfying `X_a² = -(1/4) I₂`. -/
noncomputable def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => quatMatrix2 0 (Complex.I / 2)
  | 1 => quatMatrix2 0 (1 / 2)
  | 2 => quatMatrix2 (Complex.I / 2) 0

private theorem su2Gen_sq (a : Fin 3) :
    su2Gen a * su2Gen a = (-(1 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Explicit one-parameter `SU(2)` subgroups `R_a(t) = cos(t/2) I₂ + 2 sin(t/2) X_a ∈ SUN 2`. -/
noncomputable def su2Rot (a : Fin 3) (t : ℝ) : SUN 2 :=
  match a with
  | 0 => quatToSUN2 (Real.cos (t / 2)) (Complex.I * Real.sin (t / 2)) (by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq (t / 2))
  | 1 => quatToSUN2 (Real.cos (t / 2)) (Real.sin (t / 2)) (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq (t / 2))
  | 2 => quatToSUN2 ((Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I) 0 (by
      rw [← Complex.normSq_eq_norm_sq, norm_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have hcs := Real.cos_sq_add_sin_sq (t / 2)
      nlinarith)

private theorem su2Rot_val_eq (a : Fin 3) (t : ℝ) :
    (su2Rot a t).1 = (Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (2 * Real.sin (t / 2) : ℂ) • su2Gen a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Rot, su2Gen, quatToSUN2, quatMatrix2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring

/-- Directional Lie-derivative trace observable `½ Re Tr(X_a M)` on `SUN 2`. -/
noncomputable def su2LieDir (a : Fin 3) (M : SUN 2) : ℝ :=
  (su2Gen a * M.1).trace.re / 2

theorem continuous_su2LieDir (a : Fin 3) : Continuous (su2LieDir a) := by
  unfold su2LieDir
  have hentry (i j : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hmul_c : Continuous (fun M : SUN 2 => su2Gen a * M.1) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((continuous_const.mul ((hentry 0 j).comp continuous_subtype_val)).add
      (continuous_const.mul ((hentry 1 j).comp continuous_subtype_val)))
  have htr : Continuous (fun M : SUN 2 => (su2Gen a * M.1).trace.re) := by
    have hsum : (fun M : SUN 2 => (su2Gen a * M.1).trace.re) =
        fun M => ((su2Gen a * M.1) 0 0).re + ((su2Gen a * M.1) 1 1).re := by
      funext M; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hsum]
    exact (Complex.continuous_re.comp ((hentry 0 0).comp hmul_c)).add
      (Complex.continuous_re.comp ((hentry 1 1).comp hmul_c))
  exact htr.div_const 2

theorem halfTrace_su2Rot_mul (a : Fin 3) (t : ℝ) (M : SUN 2) :
    halfTrace (su2Rot a t * M) =
      Real.cos (t / 2) * halfTrace M + 2 * Real.sin (t / 2) * su2LieDir a M := by
  unfold halfTrace su2LieDir
  change ((su2Rot a t).1 * M.1).trace.re / 2 = _
  rw [su2Rot_val_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have h2 : (2 * (Real.sin (t / 2) : ℂ)) = ((2 * Real.sin (t / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem su2LieDir_su2Rot_mul (a : Fin 3) (t : ℝ) (M : SUN 2) :
    su2LieDir a (su2Rot a t * M) =
      Real.cos (t / 2) * su2LieDir a M - (1 / 2) * Real.sin (t / 2) * halfTrace M := by
  unfold halfTrace su2LieDir
  change (su2Gen a * ((su2Rot a t).1 * M.1)).trace.re / 2 = _
  rw [su2Rot_val_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc (su2Gen a) (su2Gen a) M.1, su2Gen_sq a, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have hcoef : (2 * (Real.sin (t / 2) : ℂ)) * (-(1 / 4 : ℂ)) =
      ((-(1 / 2 * Real.sin (t / 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcoef]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- **Exact Quaternion Pythagorean Force Identity on `SU(2)`**:
For every `M : SUN 2`, `4 * ∑ a : Fin 3, (su2LieDir a M) ^ 2 = 1 - (halfTrace M) ^ 2`. -/
theorem su2_pythagorean_lieDir_sq (M : SUN 2) :
    4 * ∑ a : Fin 3, (su2LieDir a M) ^ 2 = 1 - (halfTrace M) ^ 2 := by
  obtain ⟨h11, h10, hnorm⟩ := sun2_entries_eq M
  have hnorm_re : (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 +
      ((M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply] at hnorm
    nlinarith
  have htr : halfTrace M = (M.1 0 0).re := by
    unfold halfTrace
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, h11, Complex.star_def,
      Complex.add_re, Complex.conj_re]
    ring
  have hd0 : su2LieDir 0 M = -(M.1 0 1).im / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h10, Complex.star_def, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    ring
  have hd1 : su2LieDir 1 M = -(M.1 0 1).re / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h10, Complex.star_def, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    norm_num
    ring
  have hd2 : su2LieDir 2 M = -(M.1 0 0).im / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h11, Complex.star_def, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    ring
  rw [Fin.sum_univ_three, hd0, hd1, hd2, htr]
  nlinarith [hnorm_re]

/-- **Exact `SU(2)` Haar Dyson–Schwinger Master Identity**:
For any coupling concentration `K : ℝ`, orientation `V : SUN 2`, and `C¹` test function `Φ : ℝ → ℝ`
with continuous derivative `Φ'`,
`∫ g, ((Φ'(u g) + K * Φ(u g)) * (1 - (u g)²) - 3 * (u g) * Φ(u g)) * exp(K * u g) ∂(sunHaar 2) = 0`,
where `u g = halfTrace (g * V⁻¹)`. -/
theorem su2_haar_dysonSchwinger_master (K : ℝ) (V : SUN 2)
    {Φ Φ' : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ'_cont : Continuous Φ')
    (hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (Φ' x) x) :
    (∫ g : SUN 2,
        ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
            (1 - (halfTrace (g * V⁻¹)) ^ 2) -
          3 * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
          Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
  -- Differentiate left-Haar invariance along each `su2Rot a t` (`a : Fin 3`) at `t = 0`:
  have hdir (a : Fin 3) :
      (∫ g : SUN 2,
          ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
              (su2LieDir a (g * V⁻¹)) ^ 2 -
            (1 / 4 : ℝ) * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
            Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
    let u0 : SUN 2 → ℝ := fun g => halfTrace (g * V⁻¹)
    let v0 : SUN 2 → ℝ := fun g => su2LieDir a (g * V⁻¹)
    let u_t : ℝ → SUN 2 → ℝ := fun t g => Real.cos (t / 2) * u0 g + 2 * Real.sin (t / 2) * v0 g
    let v_t : ℝ → SUN 2 → ℝ := fun t g =>
      Real.cos (t / 2) * v0 g - (1 / 2) * Real.sin (t / 2) * u0 g
    let F : ℝ → SUN 2 → ℝ := fun t g => Φ (u_t t g) * v_t t g * Real.exp (K * u_t t g)
    let F' : ℝ → SUN 2 → ℝ := fun t g =>
      ((Φ' (u_t t g) + K * Φ (u_t t g)) * (v_t t g) ^ 2 -
        (1 / 4 : ℝ) * u_t t g * Φ (u_t t g)) * Real.exp (K * u_t t g)
    have hu0_c : Continuous u0 := continuous_halfTrace.comp (continuous_mul_const V⁻¹)
    have hv0_c : Continuous v0 := (continuous_su2LieDir a).comp (continuous_mul_const V⁻¹)
    have hut_c : Continuous (fun p : ℝ × SUN 2 => u_t p.1 p.2) :=
      ((Real.continuous_cos.comp (continuous_fst.div_const 2)).mul (hu0_c.comp continuous_snd)).add
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_fst.div_const 2))).mul
          (hv0_c.comp continuous_snd))
    have hvt_c : Continuous (fun p : ℝ × SUN 2 => v_t p.1 p.2) :=
      ((Real.continuous_cos.comp (continuous_fst.div_const 2)).mul (hv0_c.comp continuous_snd)).sub
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_fst.div_const 2))).mul
          (hu0_c.comp continuous_snd))
    have hF_c (t : ℝ) : Continuous (F t) := by
      have hut1 : Continuous (u_t t) := hut_c.comp (continuous_const.prodMk continuous_id)
      have hvt1 : Continuous (v_t t) := hvt_c.comp (continuous_const.prodMk continuous_id)
      exact ((hΦ_cont.comp hut1).mul hvt1).mul (Real.continuous_exp.comp (continuous_const.mul hut1))
    have hF'_joint : Continuous (fun p : ℝ × SUN 2 => F' p.1 p.2) := by
      exact ((((hΦ'_cont.comp hut_c).add (continuous_const.mul (hΦ_cont.comp hut_c))).mul
        (hvt_c.pow 2)).sub ((continuous_const.mul hut_c).mul (hΦ_cont.comp hut_c))).mul
        (Real.continuous_exp.comp (continuous_const.mul hut_c))
    have hDF (g : SUN 2) (t : ℝ) : HasDerivAt (fun s => F s g) (F' t g) t := by
      have h_half : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t h_half
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t h_half
      have hu_d : HasDerivAt (fun s => u_t s g) (v_t t g) t := by
        have h1 := (hcos.mul_const (u0 g)).fun_add ((hsin.const_mul 2).mul_const (v0 g))
        convert h1 using 1
        dsimp only [v_t]; ring
      have hv_d : HasDerivAt (fun s => v_t s g) (-(1 / 4 : ℝ) * u_t t g) t := by
        have h1 := (hcos.mul_const (v0 g)).fun_sub ((hsin.const_mul (1 / 2 : ℝ)).mul_const (u0 g))
        convert h1 using 1
        dsimp only [u_t]; ring
      have hΦ_d : HasDerivAt (fun s => Φ (u_t s g)) (Φ' (u_t t g) * v_t t g) t := by
        simpa only [Function.comp_def] using (hΦ_deriv (u_t t g)).comp t hu_d
      have hexp_d : HasDerivAt (fun s => Real.exp (K * u_t s g))
          (Real.exp (K * u_t t g) * (K * v_t t g)) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_exp (K * u_t t g)).comp t (hu_d.const_mul K)
      have hprod := (hΦ_d.fun_mul hv_d).fun_mul hexp_d
      convert hprod using 1
      dsimp only [F']
      ring
    have hCpt := (isCompact_closedBall (0 : ℝ) 1).prod
      (isCompact_univ : IsCompact (Set.univ : Set (SUN 2)))
    obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hF'_joint.continuousOn
    have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := sunHaar 2) (F := F) (F' := F') (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => C)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t => (hF_c t).aestronglyMeasurable)
      ((hF_c 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun g t ht => hC (t, g) ⟨Metric.ball_subset_closedBall ht, mem_univ g⟩)
      (integrable_const C)
      (Eventually.of_forall fun g t _ => hDF g t)).2
    have hConst (t : ℝ) : (∫ g : SUN 2, F t g ∂(sunHaar 2)) = ∫ g : SUN 2, F 0 g ∂(sunHaar 2) := by
      have hrot_eq : F t = fun g : SUN 2 => F 0 (su2Rot a t * g) := by
        funext g
        have hu_eq : u_t t g = u_t 0 (su2Rot a t * g) := by
          dsimp only [u_t, u0, v0]
          rw [mul_assoc (su2Rot a t) g V⁻¹, halfTrace_su2Rot_mul]
          simp [Real.cos_zero, Real.sin_zero]
        have hv_eq : v_t t g = v_t 0 (su2Rot a t * g) := by
          dsimp only [v_t, u0, v0]
          rw [mul_assoc (su2Rot a t) g V⁻¹, su2LieDir_su2Rot_mul]
          simp [Real.cos_zero, Real.sin_zero]
        dsimp only [F]
        rw [hu_eq, hv_eq]
      rw [hrot_eq]
      exact integral_mul_left_eq_self (F 0) (su2Rot a t)
    simp_rw [hConst] at hInt
    have hz := hInt.unique (hasDerivAt_const (0 : ℝ) (∫ g : SUN 2, F 0 g ∂(sunHaar 2)))
    have hF'0 : F' 0 = fun g : SUN 2 =>
        ((Φ' (u0 g) + K * Φ (u0 g)) * (v0 g) ^ 2 -
          (1 / 4 : ℝ) * u0 g * Φ (u0 g)) * Real.exp (K * u0 g) := by
      funext g
      dsimp only [F', u_t, v_t]
      simp [Real.cos_zero, Real.sin_zero]
    rw [hF'0] at hz
    dsimp only [u0, v0] at hz
    exact hz
  -- Sum `4 * hdir a` over `a : Fin 3` and apply `su2_pythagorean_lieDir_sq`:
  have hsum_zero : ∑ a : Fin 3, 4 * (∫ g : SUN 2,
      ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
          (su2LieDir a (g * V⁻¹)) ^ 2 -
        (1 / 4 : ℝ) * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
        Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hdir a, mul_zero]
  have hint_a (a : Fin 3) : Integrable (fun g : SUN 2 =>
      4 * (((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
          (su2LieDir a (g * V⁻¹)) ^ 2 -
        (1 / 4 : ℝ) * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
        Real.exp (K * halfTrace (g * V⁻¹)))) (sunHaar 2) := by
    have hu_c : Continuous (fun g : SUN 2 => halfTrace (g * V⁻¹)) :=
      continuous_halfTrace.comp (continuous_mul_const V⁻¹)
    have hv_c : Continuous (fun g : SUN 2 => su2LieDir a (g * V⁻¹)) :=
      (continuous_su2LieDir a).comp (continuous_mul_const V⁻¹)
    exact (continuous_const.mul (((((hΦ'_cont.comp hu_c).add
      (continuous_const.mul (hΦ_cont.comp hu_c))).mul (hv_c.pow 2)).sub
      ((continuous_const.mul hu_c).mul (hΦ_cont.comp hu_c))).mul
      (Real.continuous_exp.comp (continuous_const.mul hu_c)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul] at hsum_zero
  rw [← integral_finsetSum Finset.univ fun a _ => hint_a a] at hsum_zero
  have hpoint_eq : (fun g : SUN 2 => ∑ a : Fin 3,
        4 * (((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
            (su2LieDir a (g * V⁻¹)) ^ 2 -
          (1 / 4 : ℝ) * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
          Real.exp (K * halfTrace (g * V⁻¹)))) =
      fun g : SUN 2 =>
        ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
            (1 - (halfTrace (g * V⁻¹)) ^ 2) -
          3 * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
          Real.exp (K * halfTrace (g * V⁻¹)) := by
    funext g
    have hpyth := su2_pythagorean_lieDir_sq (g * V⁻¹)
    calc
      ∑ a : Fin 3,
          4 * (((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
              (su2LieDir a (g * V⁻¹)) ^ 2 -
            (1 / 4 : ℝ) * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
            Real.exp (K * halfTrace (g * V⁻¹)))
          = ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
                (4 * ∑ a : Fin 3, (su2LieDir a (g * V⁻¹)) ^ 2) -
              3 * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
              Real.exp (K * halfTrace (g * V⁻¹)) := by
                rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
      _ = ((Φ' (halfTrace (g * V⁻¹)) + K * Φ (halfTrace (g * V⁻¹))) *
              (1 - (halfTrace (g * V⁻¹)) ^ 2) -
            3 * halfTrace (g * V⁻¹) * Φ (halfTrace (g * V⁻¹))) *
            Real.exp (K * halfTrace (g * V⁻¹)) := by rw [hpyth]
  rwa [hpoint_eq] at hsum_zero

/-- Master single-link Dyson–Schwinger consequence for affine profiles `Φ(u) = c₀ + c₁ * u`:
`∫ ((c₁ + K * (c₀ + c₁ * u)) * (1 - u²) - 3 * u * (c₀ + c₁ * u)) * exp(K * u) ∂(sunHaar 2) = 0`. -/
theorem su2_haar_dysonSchwinger_affine (K c₀ c₁ : ℝ) (V : SUN 2) :
    (∫ g : SUN 2,
        ((c₁ + K * (c₀ + c₁ * halfTrace (g * V⁻¹))) *
            (1 - (halfTrace (g * V⁻¹)) ^ 2) -
          3 * halfTrace (g * V⁻¹) * (c₀ + c₁ * halfTrace (g * V⁻¹))) *
          Real.exp (K * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
  refine su2_haar_dysonSchwinger_master K V
    (Φ := fun x => c₀ + c₁ * x) (Φ' := fun _ => c₁)
    (continuous_const.add (continuous_const.mul continuous_id))
    continuous_const (fun x => ?_)
  have hd := (hasDerivAt_const x c₀).fun_add ((hasDerivAt_id x).const_mul c₁)
  simpa using hd


end TruthMines.Core.MeasureTheory.GaugeTheory
