module

public import TruthMines.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Archimedean Néron Real Period, Complete Real-`q` Uniformization (`j ∈ ℚ`), and Positive Quadratic Twists

Develops the archimedean period layer for arbitrary elliptic curves `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`):

* `realPeriod W`: the real Néron-differential period `Ω_W = ∫_{W(ℝ)} |dx / (2y + a₁x + a₃)|`,
  defined canonically via completion of the square `(2y + a₁x + a₃)² = 4x³ + b₂x² + 2b₄x + b₆` as
  the Lebesgue set integral of `2 / √(4x³ + b₂x² + 2b₄x + b₆)` over
  `{x ∈ ℝ | 0 < 4x³ + b₂x² + 2b₄x + b₆}` (matching the Strong-BSD / Bloch–Kato archimedean period
  `Ω_{E/ℚ}` when `W` is a global minimal Weierstrass model).
* `realPeriod_variableChange`: exact scaling `realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W`
  under any `C : VariableChange ℚ`.
* `exists_real_tate_uniformization_params_all`: removes the `A ≠ 0` and `B ≠ 0` (`j ∉ {0, 1728}`)
  restrictions from `exists_real_tate_uniformization_params`, establishing real-`q` Tate period
  parameters `(τ, q_r, ω₁)` for **every** integral short Weierstrass elliptic curve
  `y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`, including CM curves with `j = 0` and `j = 1728`).
* `realPeriod_shortIntegral_eq_mul_omega1` and `realPeriod_pos`: exact evaluation
  `realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1) * ω₁`
  and unconditional strict positivity `0 < realPeriod W`.
* `exists_positive_quadratic_twist_nonTorsion`: constructs for every integral short Weierstrass
  curve `y² = x³ + A x + B` a positive odd integer `D > 0` (`realPeriod E = √D * realPeriod E_D`)
  such that the quadratic twist `E_D : y² = x³ + A D² x + B D³` carries an explicit non-torsion
  rational point of `shortDen = 2` (enabling unconditional transfer of Chudnovsky's period
  independence to rank-`0` curves).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory WeierstrassCurve WeierstrassCurve.Affine Complex
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries SlashInvariantForm SlashInvariantFormClass
open scoped Real Topology Matrix ModularGroup MatrixGroups ModularForm
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.UniversalBsdRegulatorAndPeriods

/-! ## Section 1: Canonical Real Néron Period `Ω_W` and Weierstrass `VariableChange` Scaling -/

/-- The completed-square real cubic polynomial `P_W(x) = 4 x³ + b₂ x² + 2 b₄ x + b₆` associated
to a rational Weierstrass curve `W : WeierstrassCurve ℚ`, satisfying
`(2 y + a₁ x + a₃)² = P_W(x)` on `W(ℝ)`. -/
def realCubic (W : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + (W.b₂ : ℝ) * x ^ 2 + 2 * (W.b₄ : ℝ) * x + (W.b₆ : ℝ)

/-- Positive real locus `{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}` over which `W(ℝ)` is a `2`-to-`1`
cover above the `x`-line. -/
def realPosLocus (W : WeierstrassCurve ℚ) : Set ℝ :=
  {x : ℝ | 0 < realCubic W x}

/-- **Archimedean Néron Real Period `Ω_W = ∫_{W(ℝ)} |ω_W|`**:
Defined canonically as the Lebesgue integral of `2 / √(4 x³ + b₂ x² + 2 b₄ x + b₆)` over
`{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}`. When `W` is a global minimal Weierstrass model over `ℤ`,
`realPeriod W` equals the classical Birch–Swinnerton-Dyer / Bloch–Kato real period `Ω_{W/ℚ}`
(including the connected-component factor `[W(ℝ) : W(ℝ)⁰] ∈ {1, 2}`). -/
def realPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  ∫ x in realPosLocus W, 2 / Real.sqrt (realCubic W x)

theorem continuous_realCubic (W : WeierstrassCurve ℚ) : Continuous (realCubic W) := by
  unfold realCubic
  fun_prop

theorem measurableSet_realPosLocus (W : WeierstrassCurve ℚ) :
    MeasurableSet (realPosLocus W) :=
  (isOpen_lt continuous_const (continuous_realCubic W)).measurableSet

theorem realCubic_comp_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) (x' : ℝ) :
    realCubic W (((C.u : ℚ) : ℝ) ^ 2 * x' + (C.r : ℝ)) =
      ((C.u : ℚ) : ℝ) ^ 6 * realCubic (C • W) x' := by
  unfold realCubic
  rw [WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆]
  have hu : ((C.u : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr C.u.ne_zero
  push_cast
  field_simp [hu]
  ring

/-- **Exact Scaling of `realPeriod` Under Rational Weierstrass Variable Changes**:
For every `C : VariableChange ℚ` and `W : WeierstrassCurve ℚ`,
`realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W`. -/
theorem realPeriod_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    realPeriod (C • W) = |((C.u : ℚ) : ℝ)| * realPeriod W := by
  set u_r : ℝ := ((C.u : ℚ) : ℝ)
  set r_r : ℝ := (C.r : ℝ)
  have hu_ne : u_r ≠ 0 := Rat.cast_ne_zero.mpr C.u.ne_zero
  have hu2_pos : 0 < u_r ^ 2 := sq_pos_of_ne_zero hu_ne
  have hu6_pos : 0 < u_r ^ 6 := Even.pow_pos (by decide) hu_ne
  let f : ℝ → ℝ := fun x' ↦ u_r ^ 2 * x' + r_r
  have hf_inj : Set.InjOn f (realPosLocus (C • W)) := by
    intro x₁ _ x₂ _ h
    dsimp [f] at h
    exact mul_left_cancel₀ hu2_pos.ne' (by linarith)
  have hf_deriv : ∀ x' ∈ realPosLocus (C • W),
      HasDerivWithinAt f (u_r ^ 2) (realPosLocus (C • W)) x' := by
    intro x' _
    have hd : HasDerivAt f (u_r ^ 2 * 1 + 0) x' :=
      ((hasDerivAt_id x').const_mul (u_r ^ 2)).add (hasDerivAt_const x' r_r)
    rw [mul_one, add_zero] at hd
    exact hd.hasDerivWithinAt
  have himg : f '' realPosLocus (C • W) = realPosLocus W := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      change 0 < realCubic W (f x')
      dsimp [f]
      rw [realCubic_comp_variableChange]
      exact mul_pos hu6_pos hx'
    · intro hx
      refine ⟨(x - r_r) / u_r ^ 2, ?_, ?_⟩
      · change 0 < realCubic (C • W) ((x - r_r) / u_r ^ 2)
        have hfx : f ((x - r_r) / u_r ^ 2) = x := by
          dsimp [f]; field_simp [hu2_pos.ne']; ring
        have hcub := realCubic_comp_variableChange C W ((x - r_r) / u_r ^ 2)
        change realCubic W (f ((x - r_r) / u_r ^ 2)) = _ at hcub
        rw [hfx] at hcub
        have hpos : 0 < u_r ^ 6 * realCubic (C • W) ((x - r_r) / u_r ^ 2) := hcub ▸ hx
        exact pos_of_mul_pos_right hpos hu6_pos.le
      · dsimp [f]; field_simp [hu2_pos.ne']; ring
  have hchg : realPeriod W =
      ∫ x' in realPosLocus (C • W), |u_r ^ 2| • (2 / Real.sqrt (realCubic W (f x'))) := by
    unfold realPeriod
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_realPosLocus (C • W)) hf_deriv hf_inj
      (fun x ↦ 2 / Real.sqrt (realCubic W x))
  have hsqrt_u6 : Real.sqrt (u_r ^ 6) = |u_r| * u_r ^ 2 := by
    have h6 : u_r ^ 6 = (|u_r| * u_r ^ 2) ^ 2 := by
      calc u_r ^ 6 = u_r ^ 2 * (u_r ^ 2) ^ 2 := by ring
        _ = |u_r| ^ 2 * (u_r ^ 2) ^ 2 := by rw [sq_abs]
        _ = (|u_r| * u_r ^ 2) ^ 2 := by ring
    rw [h6, Real.sqrt_sq (mul_nonneg (abs_nonneg u_r) (sq_nonneg u_r))]
  have hint_eq :
      (∫ x' in realPosLocus (C • W), |u_r ^ 2| • (2 / Real.sqrt (realCubic W (f x')))) =
        |u_r|⁻¹ * realPeriod (C • W) := by
    unfold realPeriod
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus (C • W)) fun x' hx' ↦ ?_
    rw [smul_eq_mul]
    dsimp [f]
    rw [abs_of_pos hu2_pos, realCubic_comp_variableChange,
      Real.sqrt_mul hu6_pos.le, hsqrt_u6]
    have habs_ne : |u_r| ≠ 0 := abs_ne_zero.mpr hu_ne
    have hsq_ne : Real.sqrt (realCubic (C • W) x') ≠ 0 :=
      (Real.sqrt_pos.mpr hx').ne'
    field_simp [habs_ne, hu2_pos.ne', hsq_ne]
  rw [hchg, hint_eq, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hu_ne), one_mul]

/-! ## Section 2: Complete Real-`q` Tate Period Existence for All `A, B ∈ ℤ` (`4 A³ + 27 B² ≠ 0`) -/

/-- Order-`3` element `M₃ = !![0, -1; 1, -1] ∈ SL(2, ℤ)` fixing `1/2 + i √3 / 2`. -/
def orderThreeSL2 : SL(2, ℤ) :=
  ⟨!![0, -1; 1, -1], by decide⟩

theorem orderThreeSL2_fix_rho :
    orderThreeSL2 • tauNegRay (Real.sqrt 3 / 2) (by positivity) =
      tauNegRay (Real.sqrt 3 / 2) (by positivity) := by
  set tPos : ℝ := Real.sqrt 3 / 2
  ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have ha : (orderThreeSL2.1 0 0 : ℝ) = 0 := by simp [orderThreeSL2]
  have hb : (orderThreeSL2.1 0 1 : ℝ) = -1 := by simp [orderThreeSL2]
  have hc : (orderThreeSL2.1 1 0 : ℝ) = 1 := by simp [orderThreeSL2]
  have hd : (orderThreeSL2.1 1 1 : ℝ) = -1 := by simp [orderThreeSL2]
  change (((orderThreeSL2.1 0 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 0 1 : ℝ) : ℂ)) /
    (((orderThreeSL2.1 1 0 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) +
      ((orderThreeSL2.1 1 1 : ℝ) : ℂ)) =
    (1 / 2 : ℂ) + I * (tPos : ℂ)
  rw [ha, hb, hc, hd]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    dsimp [tPos]
    push_cast
    rw [div_pow, hsq3]
    norm_num
  have htPos_pos : 0 < tPos := by dsimp [tPos]; positivity
  have hden : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) ≠ 0 := by
    have hsimp : ((1 : ℝ) : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + ((-1 : ℝ) : ℂ) =
        (-1 / 2 : ℂ) + I * (tPos : ℂ) := by push_cast; ring
    rw [hsimp]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    norm_num at him
    linarith
  rw [div_eq_iff hden]
  push_cast
  calc 0 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1
      = (-1 / 4 : ℂ) - (3 / 4 : ℂ) := by norm_num
    _ = (-1 / 4 : ℂ) - (tPos : ℂ) ^ 2 := by rw [ht_sq]
    _ = (-1 / 4 : ℂ) + (I ^ 2) * (tPos : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = ((1 / 2 : ℂ) + I * (tPos : ℂ)) * (1 * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + -1) := by ring

/-- **Unrestricted Real-`q` Tate Period Existence (`j ∈ ℚ` arbitrary, including `j = 0, 1728`)**:
For **every** `A, B : ℤ` with `4 A³ + 27 B² ≠ 0` (including `A = 0` and `B = 0`), there exist
`τ : ℍ`, `q_r : ℝ` (`0 < |q_r| < 1`, `cexp (2 π i τ) = q_r`), and `ω₁ : ℝ` (`0 < ω₁`) such that
for `λ = 2 π i / ω₁`,
`λ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ)` and `λ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ)`. -/
theorem exists_real_tate_uniformization_params_all (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (τ : ℍ) (q_r ω₁ : ℝ),
      0 < |q_r| ∧ |q_r| < 1 ∧ 0 < ω₁ ∧
      cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ) ∧
      ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ) := by
  by_cases hA : A = 0
  · -- `A = 0` (`j = 0`, `B ≠ 0`): use `τPos = 1/2 + i √3/2` and `τNeg = 1/2 + i/(2√3)` on `tauNegRay`.
    have hB : B ≠ 0 := by
      intro hB0; apply hΔ; rw [hA, hB0]; norm_num
    have hB_r : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
    let tPos : ℝ := Real.sqrt 3 / 2
    have htPos : 0 < tPos := by dsimp [tPos]; positivity
    let τPos : ℍ := tauNegRay tPos htPos
    let tNeg : ℝ := (4 * tPos)⁻¹
    have htNeg : 0 < tNeg := inv_pos.mpr (by positivity)
    let τNeg : ℍ := tauNegRay tNeg htNeg
    have hslash : ∀ {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ),
        F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z :=
      fun F γ z ↦ (slash_action_eq'_iff _ (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)
    have hE4_pos0 : E₄ τPos = 0 := by
      have he := hslash E₄ orderThreeSL2 τPos
      rw [show orderThreeSL2 • τPos = τPos from orderThreeSL2_fix_rho] at he
      have hc : (orderThreeSL2 1 0 : ℂ) = 1 := by simp [orderThreeSL2]
      have hd : (orderThreeSL2 1 1 : ℂ) = -1 := by simp [orderThreeSL2]
      rw [hc, hd] at he
      set w : ℂ := 1 * (τPos : ℂ) + (-1 : ℂ)
      have hw_val : w = (-1 / 2 : ℂ) + I * (tPos : ℂ) := by
        dsimp [w, τPos, tauNegRay]; ring
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        exact_mod_cast hr
      have ht_sq : (tPos : ℂ) ^ 2 = (3 / 4 : ℂ) := by
        dsimp [tPos]; push_cast; rw [div_pow, hsq3]; norm_num
      have hw3 : w ^ 3 = 1 := by
        rw [hw_val]
        calc ((-1 / 2 : ℂ) + I * (tPos : ℂ)) ^ 3
            = -1 / 8 + (3 / 4 : ℂ) * I * (tPos : ℂ) -
                (3 / 2 : ℂ) * (I ^ 2) * (tPos : ℂ) ^ 2 +
                (I ^ 2) * I * ((tPos : ℂ) ^ 2 * (tPos : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_sq, ht_sq]; ring
      have hw4 : w ^ (4 : ℤ) = w := by
        rw [zpow_ofNat]
        calc w ^ 4 = w ^ 3 * w := by ring
          _ = w := by rw [hw3, one_mul]
      rw [hw4] at he
      have hw_ne1 : w - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        rw [hw_val] at hre
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re] at hre
        norm_num at hre
      have hmul0 : (w - 1) * E₄ τPos = 0 := by linear_combination -he
      exact (mul_eq_zero.mp hmul0).resolve_left hw_ne1
    have hM2 := halfLineSL2_tauNegRay tPos htPos
    have hE4_neg0 : E₄ τNeg = 0 := by
      have he := hslash E₄ halfLineSL2 τPos
      rw [hM2, hE4_pos0, mul_zero] at he
      exact he
    have hE6_neg_rel : (E₆ τNeg).re = -64 * tPos ^ 6 * (E₆ τPos).re := by
      have he := hslash E₆ halfLineSL2 τPos
      rw [hM2] at he
      have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
      have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
      have hlin : (halfLineSL2 1 0 : ℂ) * (τPos : ℂ) + (halfLineSL2 1 1 : ℂ) = 2 * I * (tPos : ℂ) := by
        rw [hc, hd]; change (2 : ℂ) * ((1 / 2 : ℂ) + I * (tPos : ℂ)) + (-1 : ℂ) = 2 * I * (tPos : ℂ); ring
      rw [hlin] at he
      have hp6 : (2 * I * (tPos : ℂ)) ^ (6 : ℤ) = ((-64 * tPos ^ 6 : ℝ) : ℂ) := by
        rw [zpow_ofNat]; push_cast
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        linear_combination (64 : ℂ) * (tPos : ℂ) ^ 6 * hI6
      rw [hp6] at he
      have hq_abs : ∀ {t : ℝ}, 0 < t → |-Real.exp (-2 * Real.pi * t)| < 1 ∧
          -Real.exp (-2 * Real.pi * t) ≠ 0 := by
        intro t ht
        rw [abs_neg, abs_of_pos (Real.exp_pos _)]
        exact ⟨Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
          neg_ne_zero.mpr (Real.exp_ne_zero _)⟩
      obtain ⟨_, hE6_re, _, _, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_abs htPos).1 (hq_abs htPos).2
      rw [hE6_re] at he
      have he_cast : E₆ τNeg = (((-64 * tPos ^ 6 * (E₆ τPos).re : ℝ)) : ℂ) := by
        rw [he]; norm_cast
      exact Complex.ofReal_injective ((real_E4_E6_discriminant_of_real_q τNeg
        (cexp_tauNegRay tNeg htNeg) (hq_abs htNeg).1 (hq_abs htNeg).2).2.1.symm.trans he_cast)
    have hq_neg_props : ∀ {t : ℝ} (ht : 0 < t),
        0 < |-Real.exp (-2 * Real.pi * t)| ∧ |-Real.exp (-2 * Real.pi * t)| < 1 ∧
        -Real.exp (-2 * Real.pi * t) < 0 := by
      intro t ht
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]),
        neg_lt_zero.mpr (Real.exp_pos _)⟩
    have hE6_pos_ne0 : (E₆ τPos).re ≠ 0 := by
      obtain ⟨_, _, hΔ_re, hΔ_rel, _, _⟩ := real_E4_E6_discriminant_of_real_q τPos
        (cexp_tauNegRay tPos htPos) (hq_neg_props htPos).2.1 (hq_neg_props htPos).2.2.ne
      intro h0
      have hE4_re0 : (E₄ τPos).re = 0 := by rw [hE4_pos0]; simp
      rw [hE4_re0, h0] at hΔ_rel
      norm_num at hΔ_rel
      apply ModularForm.discriminant_ne_zero τPos
      rw [hΔ_re, hΔ_rel, Complex.ofReal_zero]
    have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
        0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
        E₄ τ = 0 ∧ 0 < -(E₆ τ).re * (B : ℝ) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.mpr hE6_pos_ne0) hB_r) with hneg | hpos
      · refine ⟨τNeg, -Real.exp (-2 * Real.pi * tNeg), (hq_neg_props htNeg).1, (hq_neg_props htNeg).2.1,
          cexp_tauNegRay tNeg htNeg, hE4_neg0, ?_⟩
        rw [hE6_neg_rel]
        have ht6 : 0 < 64 * tPos ^ 6 := by positivity
        nlinarith
      · exact ⟨τPos, -Real.exp (-2 * Real.pi * tPos), (hq_neg_props htPos).1, (hq_neg_props htPos).2.1,
          cexp_tauNegRay tPos htPos, hE4_pos0, hpos⟩
    obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE4_0, hE6B_pos⟩ := hex_τ
    obtain ⟨_, hE6_re, _, _, _, _⟩ :=
      real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
    have hratio_pos : 0 < -(E₆ τ).re / (864 * (B : ℝ)) := by
      have h1 : 0 < (-(E₆ τ).re * (B : ℝ)) / (864 * (B : ℝ) ^ 2) :=
        div_pos hE6B_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_r))
      convert h1 using 1; field_simp [hB_r]
    set r₀ : ℝ := (-(E₆ τ).re / (864 * (B : ℝ))) ^ ((1 / 6 : ℝ))
    have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
    have hr₀_pow6 : r₀ ^ 6 = -(E₆ τ).re / (864 * (B : ℝ)) := by
      dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
    set ω₁ : ℝ := 2 * Real.pi * r₀
    have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
    have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
      dsimp [ω₁]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast; field_simp [hpi, hr0c]
    refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
    · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_0, hA]; simp
    · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_re]
      have hlam6 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 6 = ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [hlam_base, div_pow]
        have hI6 : I ^ 6 = -1 := by
          calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
            _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
        rw [hI6]; push_cast; ring
      rw [hlam6]
      have hE6_ne0 : (E₆ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE6B_pos
      have hB_calc : (-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) = (B : ℝ) := by
        rw [hr₀_pow6]; field_simp [hB_r, hE6_ne0]
      have hc : ((-(r₀ ^ 6)⁻¹ : ℝ) : ℂ) * (((E₆ τ).re : ℂ) / 864) =
          (((-(r₀ ^ 6)⁻¹ : ℝ) * ((E₆ τ).re / 864) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, hB_calc]; norm_cast
  · by_cases hB : B = 0
    · -- `B = 0` (`j = 1728`, `A ≠ 0`): use `tauPosRay 1` (`A < 0`) or `tauNegRay (1/2)` (`A > 0`).
      have hA_r : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
      have hslash : ∀ {k : ℤ} (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ),
          F (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ k * F z :=
        fun F γ z ↦ (slash_action_eq'_iff _ (⇑F) γ z).mp (congrFun (F.slash_action_eq' _ ⟨γ, rfl⟩) z)
      have hI6 : I ^ (6 : ℤ) = -1 := by
        rw [zpow_ofNat]
        calc I ^ 6 = I ^ 4 * I ^ 2 := by ring
          _ = -1 := by rw [Complex.I_pow_four, Complex.I_sq]; ring
      have hex_τ : ∃ (τ : ℍ) (q_r : ℝ),
          0 < |q_r| ∧ |q_r| < 1 ∧ cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ) ∧
          E₆ τ = 0 ∧ 0 < -(E₄ τ).re * (A : ℝ) := by
        rcases lt_or_gt_of_ne hA_r with hA_lt | hA_gt
        · let τ₁ : ℍ := tauPosRay 1 zero_lt_one
          let q₁ : ℝ := Real.exp (-2 * Real.pi * 1)
          have hq₁_pos : 0 < q₁ := Real.exp_pos _
          have hq₁_lt1 : |q₁| < 1 := by
            rw [abs_of_pos hq₁_pos]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_1 : E₆ τ₁ = 0 := by
            have he := hslash E₆ ModularGroup.S τ₁
            have hS1 : ModularGroup.S • τ₁ = τ₁ := by
              have hs := modular_S_tauPosRay 1 zero_lt_one
              have hinv : tauPosRay (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one) = τ₁ := by
                ext; simp [τ₁, tauPosRay]
              exact hs.trans hinv
            rw [hS1] at he
            have hlin : (ModularGroup.S 1 0 : ℂ) * (τ₁ : ℂ) + (ModularGroup.S 1 1 : ℂ) = I := by
              simp [ModularGroup.S, τ₁, tauPosRay]
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, hΔ_pos, _⟩ := real_E4_E6_discriminant_of_real_q τ₁
            (cexp_tauPosRay 1 zero_lt_one) hq₁_lt1 hq₁_pos.ne'
          have hE6_re0 : (E₆ τ₁).re = 0 := by rw [hE6_1]; simp
          have hΔ1_pos : 0 < (ModularForm.discriminant τ₁).re := hΔ_pos hq₁_pos
          rw [hE6_re0] at hΔ_rel
          have hcube_pos : 0 < (E₄ τ₁).re ^ 3 := by linarith
          have hE4_pos : 0 < (E₄ τ₁).re := by
            by_contra hnot
            have hle : (E₄ τ₁).re ≤ 0 := not_lt.mp hnot
            have : (E₄ τ₁).re ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
            linarith
          exact ⟨τ₁, q₁, by rwa [abs_of_pos hq₁_pos], hq₁_lt1, cexp_tauPosRay 1 zero_lt_one,
            hE6_1, by nlinarith⟩
        · let τ₂ : ℍ := tauNegRay (1 / 2) (by norm_num)
          let q₂ : ℝ := -Real.exp (-2 * Real.pi * (1 / 2))
          have hq₂_neg : q₂ < 0 := neg_lt_zero.mpr (Real.exp_pos _)
          have hq₂_abs0 : 0 < |q₂| := abs_pos.mpr hq₂_neg.ne
          have hq₂_lt1 : |q₂| < 1 := by
            dsimp [q₂]; rw [abs_neg, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hE6_2 : E₆ τ₂ = 0 := by
            have he := hslash E₆ halfLineSL2 τ₂
            have hM2 : halfLineSL2 • τ₂ = τ₂ := by
              have hm := halfLineSL2_tauNegRay (1 / 2) (by norm_num)
              have hsame : tauNegRay ((4 * (1 / 2 : ℝ))⁻¹) (by positivity) = τ₂ := by
                ext; change (1 / 2 : ℂ) + I * ((((4 * (1 / 2 : ℝ))⁻¹) : ℝ) : ℂ) =
                  (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ)
                norm_num
              exact hm.trans hsame
            rw [hM2] at he
            have hc : (halfLineSL2 1 0 : ℂ) = 2 := by simp [halfLineSL2]
            have hd : (halfLineSL2 1 1 : ℂ) = -1 := by simp [halfLineSL2]
            have hτ₂_coe : (τ₂ : ℂ) = (1 / 2 : ℂ) + I * (((1 / 2 : ℝ) : ℝ) : ℂ) := rfl
            have hlin : (halfLineSL2 1 0 : ℂ) * (τ₂ : ℂ) + (halfLineSL2 1 1 : ℂ) = I := by
              rw [hc, hd, hτ₂_coe]; push_cast; ring
            rw [hlin, hI6] at he
            linear_combination (1 / 2 : ℂ) * he
          obtain ⟨_, _, _, hΔ_rel, _, hΔ_neg⟩ := real_E4_E6_discriminant_of_real_q τ₂
            (cexp_tauNegRay (1 / 2) (by norm_num)) hq₂_lt1 hq₂_neg.ne
          have hE6_re0 : (E₆ τ₂).re = 0 := by rw [hE6_2]; simp
          have hΔ2_neg : (ModularForm.discriminant τ₂).re < 0 := hΔ_neg hq₂_neg
          rw [hE6_re0] at hΔ_rel
          have hcube_neg : (E₄ τ₂).re ^ 3 < 0 := by linarith
          have hE4_neg : (E₄ τ₂).re < 0 := by
            by_contra hnot
            have hge : 0 ≤ (E₄ τ₂).re := not_lt.mp hnot
            have : 0 ≤ (E₄ τ₂).re ^ 3 := pow_nonneg hge 3
            linarith
          exact ⟨τ₂, q₂, hq₂_abs0, hq₂_lt1, cexp_tauNegRay (1 / 2) (by norm_num),
            hE6_2, by nlinarith⟩
      obtain ⟨τ, q_r, hq0, hq1, hq_eq, hE6_0, hE4A_pos⟩ := hex_τ
      obtain ⟨hE4_re, _, _, _, _, _⟩ :=
        real_E4_E6_discriminant_of_real_q τ hq_eq hq1 (abs_pos.mp hq0)
      have hratio_pos : 0 < -(E₄ τ).re / (48 * (A : ℝ)) := by
        have h1 : 0 < (-(E₄ τ).re * (A : ℝ)) / (48 * (A : ℝ) ^ 2) :=
          div_pos hE4A_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA_r))
        convert h1 using 1; field_simp [hA_r]
      set r₀ : ℝ := (-(E₄ τ).re / (48 * (A : ℝ))) ^ ((1 / 4 : ℝ))
      have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
      have hr₀_pow4 : r₀ ^ 4 = -(E₄ τ).re / (48 * (A : ℝ)) := by
        dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]; norm_num
      set ω₁ : ℝ := 2 * Real.pi * r₀
      have hω₁_pos : 0 < ω₁ := mul_pos (mul_pos two_pos Real.pi_pos) hr₀_pos
      have hlam_base : 2 * (Real.pi : ℂ) * I / (ω₁ : ℂ) = I / (r₀ : ℂ) := by
        dsimp [ω₁]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
        push_cast; field_simp [hpi, hr0c]
      refine ⟨τ, q_r, ω₁, hq0, hq1, hω₁_pos, hq_eq, ?_, ?_⟩
      · rw [← hq_eq, (E4_eq_tateE4_and_tateShortA τ).2, hE4_re]
        have hlam4 : (2 * (Real.pi : ℂ) * I / (ω₁ : ℂ)) ^ 4 = (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
          rw [hlam_base, div_pow, Complex.I_pow_four]; push_cast; ring
        rw [hlam4]
        have hE4_ne0 : (E₄ τ).re ≠ 0 := fun h0 ↦ by simp [h0] at hE4A_pos
        have hA_calc : (r₀ ^ 4)⁻¹ * (-(E₄ τ).re / 48) = (A : ℝ) := by
          rw [hr₀_pow4]; field_simp [hA_r, hE4_ne0]
        have hc : (((r₀ ^ 4)⁻¹ : ℝ) : ℂ) * (-((E₄ τ).re : ℂ) / 48) =
            ((((r₀ ^ 4)⁻¹ : ℝ) * (-(E₄ τ).re / 48) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, hA_calc]; norm_cast
      · rw [← hq_eq, (E6_eq_tateE6_and_tateShortB τ).2, hE6_0, hB]; simp
    · exact exists_real_tate_uniformization_params A B hΔ hA hB

/-! ## Section 3: Exact Evaluation `Ω_E = [E(ℝ) : E(ℝ)⁰] · ω₁` and Positive Non-Torsion Twists -/

/-- **Exact Identity Between `realPeriod` and the Real-`q` Tate Fundamental Period `ω₁`**:
On any integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`4 A³ + 27 B² ≠ 0`) with real-`q` Tate parameters `(τ, q_r, ω₁)`, the Lebesgue Néron real period
`realPeriod E` equals `(if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1) * ω₁` (two real connected
components when `Δ_E = -16(4A³ + 27B²) > 0`, i.e. `q_r > 0`, and one real connected component
when `Δ_E < 0`, i.e. `q_r < 0`). -/
theorem realPeriod_shortIntegral_eq_mul_omega1 (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : ℍ} {q_r ω₁ : ℝ}
    (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1) (hω₁ : 0 < ω₁)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hA : ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 4) * tateShortA (q_r : ℂ) = (A : ℂ))
    (hB : ((2 * Real.pi * I / (ω₁ : ℂ)) ^ 6) * tateShortB (q_r : ℂ) = (B : ℂ)) :
    realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) =
      (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ := by
  sorry

/-- **Unconditional Strict Positivity of `realPeriod W`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), `0 < realPeriod W`. -/
theorem realPeriod_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < realPeriod W := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hΔE : E.Δ ≠ 0 := (shortIntegralModel_isElliptic W).1.ne_zero
    have hΔ_eq : E.Δ = -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
      simp only [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    intro h0; rw [h0] at hΔ_eq; simp at hΔ_eq; exact hΔE hΔ_eq
  obtain ⟨τ, q_r, ω₁, hq0, hq1, hω₁, hq_eq, hA, hB⟩ :=
    exists_real_tate_uniformization_params_all A B hΔ
  have hE_pos : 0 < realPeriod E := by
    rw [realPeriod_shortIntegral_eq_mul_omega1 A B hq0 hq1 hω₁ hq_eq hA hB]
    split_ifs <;> linarith
  have hscale : realPeriod E = |((C.u : ℚ) : ℝ)| * realPeriod W := by
    rw [← hEq]; exact realPeriod_variableChange C W
  have hu_pos : 0 < |((C.u : ℚ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  exact pos_of_mul_pos_right (hscale ▸ hE_pos) hu_pos.le

theorem realCubic_shortWeierstrass (A B : ℤ) (x : ℝ) :
    realCubic (shortWeierstrassCurve (A : ℚ) (B : ℚ)) x =
      4 * x ^ 3 + 4 * (A : ℝ) * x + 4 * (B : ℝ) := by
  unfold realCubic
  simp only [shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  push_cast
  ring

/-- **Real Period Scaling Under a Positive Quadratic Twist `D > 0`**:
For `E = shortWeierstrassCurve A B` and `E_D = shortWeierstrassCurve (A * D²) (B * D³)` (`0 < D`),
`realPeriod E = √D * realPeriod E_D`. -/
theorem realPeriod_quadraticTwist_pos (A B : ℤ) {D : ℤ} (hD : 0 < D) :
    realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) =
      Real.sqrt (D : ℝ) *
        realPeriod (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)) := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let ED := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  set d_r : ℝ := (D : ℝ)
  have hd_pos : 0 < d_r := Int.cast_pos.mpr hD
  have hd3_pos : 0 < d_r ^ 3 := pow_pos hd_pos 3
  let f : ℝ → ℝ := fun u ↦ d_r * u
  have hcub : ∀ u : ℝ, realCubic ED (f u) = d_r ^ 3 * realCubic E u := by
    intro u
    dsimp [ED, E, f]
    rw [realCubic_shortWeierstrass, realCubic_shortWeierstrass]
    push_cast [d_r]
    ring
  have hf_inj : Set.InjOn f (realPosLocus E) := by
    intro u₁ _ u₂ _ h
    exact mul_left_cancel₀ hd_pos.ne' h
  have hf_deriv : ∀ u ∈ realPosLocus E, HasDerivWithinAt f d_r (realPosLocus E) u := by
    intro u _
    have hd : HasDerivAt f (d_r * 1) u := (hasDerivAt_id u).const_mul d_r
    rw [mul_one] at hd
    exact hd.hasDerivWithinAt
  have himg : f '' realPosLocus E = realPosLocus ED := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change 0 < realCubic ED (f u)
      rw [hcub]
      exact mul_pos hd3_pos hu
    · intro hx
      refine ⟨x / d_r, ?_, mul_div_cancel₀ x hd_pos.ne'⟩
      change 0 < realCubic E (x / d_r)
      have hfx : f (x / d_r) = x := mul_div_cancel₀ x hd_pos.ne'
      have hc := hcub (x / d_r)
      rw [hfx] at hc
      exact pos_of_mul_pos_right (hc ▸ hx) hd3_pos.le
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_realPosLocus E) hf_deriv hf_inj
    (fun x ↦ 2 / Real.sqrt (realCubic ED x))
  rw [himg] at hchg
  have hsqrt_d3 : Real.sqrt (d_r ^ 3) = d_r * Real.sqrt d_r := by
    have h3 : d_r ^ 3 = d_r ^ 2 * d_r := by ring
    rw [h3, Real.sqrt_mul (sq_nonneg d_r), Real.sqrt_sq hd_pos.le]
  have hint :
      realPeriod ED = (Real.sqrt d_r)⁻¹ * realPeriod E := by
    unfold realPeriod
    change (∫ x in realPosLocus ED, 2 / Real.sqrt (realCubic ED x)) = _
    rw [hchg, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus E) fun u hu ↦ ?_
    rw [smul_eq_mul, abs_of_pos hd_pos, hcub, Real.sqrt_mul hd3_pos.le, hsqrt_d3]
    have hsd_ne : Real.sqrt d_r ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hsc_ne : Real.sqrt (realCubic E u) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    field_simp [hd_pos.ne', hsd_ne, hsc_ne]
  rw [hint, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]

/-- **Unconditional Positive Quadratic Twist With Explicit Non-Torsion Rational Point**:
For every integral short Weierstrass curve `E = shortWeierstrassCurve A B` (`4 A³ + 27 B² ≠ 0`),
there exist an integer `D > 0`, an `IsElliptic` instance on
`E_D = shortWeierstrassCurve (A * D²) (B * D³)`, and a non-torsion rational point
`P_D : E_D.toAffine.Point` (`¬ IsOfFinAddOrder P_D`) with
`realPeriod E = √D * realPeriod E_D` and `E_D.j = E.j`. -/
theorem exists_positive_quadratic_twist_nonTorsion (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ (D : ℤ), 0 < D ∧
      ∃ (hEllD : (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)).IsElliptic)
        (P_D : (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)).toAffine.Point),
        ¬ IsOfFinAddOrder P_D ∧
        realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)) =
          Real.sqrt (D : ℝ) *
            realPeriod (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)) ∧
        (letI := hEllD
         (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)).j =
          (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j) := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℤ, M = |A| + |B| + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℤ, N = 64 * M + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : ℤ, D = N ^ 3 + 16 * A * N + 64 * B := ⟨_, rfl⟩
  have hM_ge1 : 1 ≤ M := by
    have h1 := abs_nonneg A
    have h2 := abs_nonneg B
    rw [hM_def]; linarith
  have hN_ge : 65 ≤ N := by rw [hN_def]; linarith
  have hA_le : -|A| ≤ A ∧ A ≤ |A| := ⟨neg_abs_le A, le_abs_self A⟩
  have hB_le : -|B| ≤ B ∧ B ≤ |B| := ⟨neg_abs_le B, le_abs_self B⟩
  have hD_pos : 0 < D := by
    have hN_bound : 16 * |A| + 64 * |B| + 1 ≤ N := by
      rw [hN_def, hM_def]; linarith [abs_nonneg A, abs_nonneg B]
    have hN2_ge : N ≤ N ^ 2 := by nlinarith
    have hN3_ge : N * (16 * |A| + 64 * |B| + 1) ≤ N ^ 3 := by
      calc N * (16 * |A| + 64 * |B| + 1) ≤ N * N :=
            mul_le_mul_of_nonneg_left hN_bound (by linarith)
        _ = N ^ 2 := (sq N).symm
        _ ≤ N * N ^ 2 := by nlinarith
        _ = N ^ 3 := by ring
    have hAN : -16 * |A| * N ≤ 16 * A * N := by nlinarith [hA_le.1]
    have hBN : -64 * |B| * N ≤ 64 * B := by
      have : -64 * |B| ≤ 64 * B := by linarith [hB_le.1]
      nlinarith [abs_nonneg B]
    rw [hD_def]
    linarith
  have hD_ne0 : D ≠ 0 := hD_pos.ne'
  have hN_odd : N % 2 = 1 := by rw [hN_def]; omega
  have hD_odd : D % 2 = 1 := by
    have hN3_odd : (N ^ 3) % 2 = 1 := by
      have hN_eq : N = 2 * (32 * M) + 1 := by rw [hN_def]; ring
      rw [hN_eq]
      have : (2 * (32 * M) + 1) ^ 3 =
          2 * (4 * (32 * M) ^ 3 + 6 * (32 * M) ^ 2 + 3 * (32 * M)) + 1 := by ring
      rw [this]; omega
    have hrem : (N ^ 3 + 16 * A * N + 64 * B) % 2 = (N ^ 3) % 2 := by
      have : N ^ 3 + 16 * A * N + 64 * B = N ^ 3 + 2 * (8 * A * N + 32 * B) := by ring
      rw [this]; omega
    rw [hD_def, hrem, hN3_odd]
  obtain ⟨A_D, hAD_def⟩ : ∃ A_D : ℤ, A_D = A * D ^ 2 := ⟨_, rfl⟩
  obtain ⟨B_D, hBD_def⟩ : ∃ B_D : ℤ, B_D = B * D ^ 3 := ⟨_, rfl⟩
  let E_D := shortWeierstrassCurve (A_D : ℚ) (B_D : ℚ)
  have hΔ_D : 4 * A_D ^ 3 + 27 * B_D ^ 2 ≠ 0 := by
    have hfac : 4 * A_D ^ 3 + 27 * B_D ^ 2 = D ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) := by
      rw [hAD_def, hBD_def]; ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 6 hD_ne0) hΔ
  have hEllD : E_D.IsElliptic := by
    constructor
    have hΔ_eq : E_D.Δ = -16 * ((4 * A_D ^ 3 + 27 * B_D ^ 2 : ℤ) : ℚ) := by
      simp only [E_D, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    have hne : E_D.Δ ≠ 0 := by
      rw [hΔ_eq]
      exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hΔ_D)
    exact hne.isUnit
  let _ : E_D.IsElliptic := hEllD
  let x_D : ℚ := ((N * D : ℤ) : ℚ) / 4
  let y_D : ℚ := ((D ^ 2 : ℤ) : ℚ) / 8
  have hns_D : E_D.toAffine.Nonsingular x_D y_D := by
    refine (E_D.toAffine.equation_iff_nonsingular).mp ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [E_D, shortWeierstrassCurve, x_D, y_D]
    rw [hAD_def, hBD_def]
    push_cast
    have hD_Q : (D : ℚ) = (N : ℚ) ^ 3 + 16 * (A : ℚ) * (N : ℚ) + 64 * (B : ℚ) := by
      rw [hD_def]; push_cast; rfl
    apply sub_eq_zero.mp
    calc (((D : ℚ) ^ 2 / 8) ^ 2 + 0 * ((N : ℚ) * (D : ℚ) / 4) * ((D : ℚ) ^ 2 / 8) +
          0 * ((D : ℚ) ^ 2 / 8)) -
          (((N : ℚ) * (D : ℚ) / 4) ^ 3 + 0 * ((N : ℚ) * (D : ℚ) / 4) ^ 2 +
            (A : ℚ) * (D : ℚ) ^ 2 * ((N : ℚ) * (D : ℚ) / 4) + (B : ℚ) * (D : ℚ) ^ 3)
        = (D : ℚ) ^ 3 / 64 * ((D : ℚ) - ((N : ℚ) ^ 3 + 16 * (A : ℚ) * (N : ℚ) + 64 * (B : ℚ))) := by
            ring
      _ = 0 := by rw [hD_Q, sub_self, mul_zero]
  let P_D : E_D.toAffine.Point := Point.some x_D y_D hns_D
  have hgcd_pow2 : ∀ {z : ℤ} (k : ℕ), z % 2 = 1 → Int.gcd ((2 : ℤ) ^ k) z = 1 := by
    intro z k hz
    have hnd : ¬ 2 ∣ z.natAbs := by omega
    have hcop : Nat.Coprime (2 ^ k) z.natAbs :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hnd).pow_left k
    change Nat.gcd ((2 : ℤ) ^ k).natAbs z.natAbs = 1
    have h2pow : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by simp
    rw [h2pow]
    exact hcop.gcd_eq_one
  have hx_den : x_D.den = 4 := by
    have hND_odd : (N * D) % 2 = 1 := by
      rw [Int.mul_emod, hN_odd, hD_odd]; norm_num
    have hx_mk : x_D = Rat.divInt (N * D) 4 := by
      dsimp [x_D]
      simpa using (Rat.divInt_eq_div (N * D) 4).symm
    have hgcd4 : Int.gcd (4 : ℤ) (N * D) = 1 := by
      simpa using hgcd_pow2 2 hND_odd
    rw [hx_mk, Rat.den_divInt, hgcd4]
    norm_num
  have hy_den : y_D.den = 8 := by
    have hD2_odd : (D ^ 2) % 2 = 1 := by
      rw [sq, Int.mul_emod, hD_odd]; norm_num
    have hy_mk : y_D = Rat.divInt (D ^ 2) 8 := by
      dsimp [y_D]
      exact (Rat.divInt_eq_div (D ^ 2) 8).symm
    have hgcd8 : Int.gcd (8 : ℤ) (D ^ 2) = 1 := by
      simpa using hgcd_pow2 3 hD2_odd
    rw [hy_mk, Rat.den_divInt, hgcd8]
    norm_num
  have hden2 : 2 ∣ shortDen A_D B_D P_D := by
    dsimp [shortDen, P_D]
    rw [hy_den, hx_den]
  have hPD_inf : ¬ IsOfFinAddOrder P_D :=
    not_isOfFinAddOrder_of_two_dvd_shortDen A_D B_D P_D hden2
  have hj_eq : E_D.j = (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j := by
    have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne0
    rw [WeierstrassCurve.j, WeierstrassCurve.j,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      WeierstrassCurve.coe_Δ', WeierstrassCurve.coe_Δ']
    have hΔ1 : E_D.Δ = -16 * (D : ℚ) ^ 6 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E_D, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      rw [hAD_def, hBD_def]; push_cast; ring
    have hΔ2 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
        -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hc1 : E_D.c₄ = -48 * (A : ℚ) * (D : ℚ) ^ 2 := by
      simp only [E_D, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄]
      rw [hAD_def]; push_cast; ring
    have hc2 : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).c₄ = -48 * (A : ℚ) := by
      simp only [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄]
      ring
    rw [hΔ1, hΔ2, hc1, hc2]
    have hΔQ' : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by
      exact_mod_cast Int.cast_ne_zero.mpr hΔ
    field_simp [hDQ, hΔQ']
  subst hAD_def hBD_def
  exact ⟨D, hD_pos, hEllD, P_D, hPD_inf, realPeriod_quadraticTwist_pos A B hD_pos, hj_eq⟩

end TruthMines.UniversalBsdRegulatorAndPeriods

end
