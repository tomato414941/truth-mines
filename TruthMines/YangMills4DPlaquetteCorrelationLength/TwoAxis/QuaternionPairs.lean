module

public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.TwistedAction
import Mathlib.Analysis.Matrix.Normed

/-!
# Almost anticommuting pairs in `SU(2)`

The Hilbert–Schmidt distance `sd` on `SU(2)` is invariant under both translations.  Two elements
that anticommute up to `δ` are simultaneously conjugate, up to `6 δ`, to the standard pair
`qI = diag (i, -i)`, `qJ = !![0, -1; 1, 0]`.  An element that commutes with the standard pair up to
`δ` is within `δ` of the center.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Matrix TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory

/-- The Hilbert–Schmidt norm. -/
noncomputable def hs (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := √(hsNormSq A)

theorem hs_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ hs A := Real.sqrt_nonneg _

theorem hs_sq (A : Matrix (Fin 2) (Fin 2) ℂ) : hs A ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

theorem hsNormSq_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    hsNormSq A = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) := by
  simp [hsNormSq, Fin.sum_univ_two]

theorem hs_add_le (A B : Matrix (Fin 2) (Fin 2) ℂ) : hs (A + B) ≤ hs A + hs B := by
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.frobeniusNormedAddCommGroup
  have h : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, hs A = ‖A‖ := fun A => by
    rw [Matrix.frobenius_norm_def, hs, hsNormSq, Real.sqrt_eq_rpow]
    simp
  rw [h, h, h]
  exact norm_add_le A B

theorem hs_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : hs (-A) = hs A := by rw [hs, hs, hsNormSq_neg]

theorem hs_sub_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) : hs (A - B) = hs (B - A) := by
  rw [← hs_neg, neg_sub]

theorem hs_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : hs (c • A) = ‖c‖ * hs A := by
  rw [hs, hs, hsNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem hs_mul_left (U : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) : hs (U.1 * A) = hs A := by
  rw [hs, hs, hsNormSq_mul_left_unitary U.2.1]

theorem hs_mul_right (U : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) : hs (A * U.1) = hs A := by
  rw [hs, hs, hsNormSq_mul_right_unitary _ U.2.1]

theorem hs_unitary (U : SUN 2) : hs U.1 = √2 := by
  rw [hs, hsNormSq_unitary U.2.1]; simp

/-- The Hilbert–Schmidt distance on `SU(2)`. -/
noncomputable def sd (U V : SUN 2) : ℝ := hs (U.1 - V.1)

theorem sd_nonneg (U V : SUN 2) : 0 ≤ sd U V := hs_nonneg _

@[simp] theorem sd_self (U : SUN 2) : sd U U = 0 := by simp [sd, hs, hsNormSq]

theorem sd_comm (U V : SUN 2) : sd U V = sd V U := hs_sub_comm _ _

theorem sd_triangle (U V W : SUN 2) : sd U W ≤ sd U V + sd V W := by
  have h := hs_add_le (U.1 - V.1) (V.1 - W.1)
  rwa [sub_add_sub_cancel] at h

theorem sd_mul_left (W U V : SUN 2) : sd (W * U) (W * V) = sd U V := by
  unfold sd
  rw [← hs_mul_left W (U.1 - V.1), Matrix.mul_sub]
  rfl

theorem sd_mul_right (U V W : SUN 2) : sd (U * W) (V * W) = sd U V := by
  unfold sd
  rw [← hs_mul_right W (U.1 - V.1), Matrix.sub_mul]
  rfl

theorem sd_inv (U V : SUN 2) : sd U⁻¹ V⁻¹ = sd U V := by
  rw [← sd_mul_left U, ← sd_mul_right _ _ V, mul_inv_cancel, one_mul, inv_mul_cancel_right,
    sd_comm]

theorem sd_mul_mul_le (U V U' V' : SUN 2) : sd (U * U') (V * V') ≤ sd U V + sd U' V' := by
  have h := sd_triangle (U * U') (V * U') (V * V')
  rwa [sd_mul_right, sd_mul_left] at h

theorem sd_conj (g U V : SUN 2) : sd (g * U * g⁻¹) (g * V * g⁻¹) = sd U V := by
  rw [sd_mul_right, sd_mul_left]

theorem sd_sq_one (U : SUN 2) : sd U 1 ^ 2 = 4 * (1 - U.1.trace.re / 2) := by
  rw [sd, hs_sq, OneMemClass.coe_one, unitary_hsNormSq_sub_one_eq_two_mul_defect U.2.1]
  push_cast
  ring

/-! ### Quaternions as matrices -/

/-- Real multiples of elements of `SU(2)`. -/
def IsQuat (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A 1 1 = star (A 0 0) ∧ A 0 1 = -star (A 1 0)

theorem SUN.isQuat (U : SUN 2) : IsQuat U.1 := by
  have h1 : star U.1 = U.1.adjugate := by
    have h2 : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2.1)
    have h3 : U.1 * U.1.adjugate = 1 := by
      rw [Matrix.mul_adjugate, show U.1.det = 1 from U.2.2, one_smul]
    calc star U.1 = star U.1 * (U.1 * U.1.adjugate) := by rw [h3, Matrix.mul_one]
      _ = U.1.adjugate := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at h1
  have h00 := congrFun (congrFun h1 0) 0
  have h01 := congrFun (congrFun h1 0) 1
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  exact ⟨h00.symm, by rw [h01, neg_neg]⟩

theorem IsQuat.sub {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuat A) (hB : IsQuat B) :
    IsQuat (A - B) := by
  refine ⟨?_, ?_⟩
  · simp [hA.1, hB.1]
  · simp only [Matrix.sub_apply, hA.2, hB.2, star_sub]; ring

theorem IsQuat.hsNormSq_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuat A) :
    hsNormSq A = 2 * (‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2) := by
  rw [hsNormSq_two, hA.1, hA.2, norm_neg, norm_star, norm_star]
  ring

/-- A nonzero quaternion is a positive multiple of an element of `SU(2)`. -/
theorem IsQuat.exists_smul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuat A) {r : ℝ} (hr : 0 < r)
    (h : ‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 = r ^ 2) : ∃ U : SUN 2, A = (r : ℂ) • U.1 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h2 : A 0 0 * star (A 0 0) + A 1 0 * star (A 1 0) = (r : ℂ) ^ 2 := by
    rw [complex_mul_star_eq_norm_sq, complex_mul_star_eq_norm_sq, ← Complex.ofReal_add, h,
      Complex.ofReal_pow]
  let B : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ)⁻¹ • A
  have hB : B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.smul_apply,
          smul_eq_mul, star_mul', Fin.zero_eta, Fin.mk_one, hA.1, hA.2, map_neg, Complex.conj_conj,
          star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq] <;>
        simp only [Complex.star_def] at h2
      · field_simp
        linear_combination h2
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · field_simp
        linear_combination h2
    · rw [Matrix.det_fin_two]
      simp only [B, Matrix.smul_apply, smul_eq_mul, hA.1, hA.2]
      field_simp
      linear_combination h2
  exact ⟨⟨B, hB⟩, by simp only [B, smul_smul, mul_inv_cancel₀ hrc, one_smul]⟩

/-- The unit quaternion `diag (i, -i)`. -/
def qI : SUN 2 := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

/-- The unit quaternion `!![0, -1; 1, 0]`. -/
def qJ : SUN 2 := ⟨!![0, -1; 1, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

theorem qI_val : qI.1 = !![Complex.I, 0; 0, -Complex.I] := rfl

theorem qJ_val : qJ.1 = !![0, -1; 1, 0] := rfl

theorem qI_sq : qI.1 * qI.1 = -1 := by
  rw [qI_val]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem qJ_sq : qJ.1 * qJ.1 = -1 := by
  rw [qJ_val]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem qJ_mul_qI_val : qJ.1 * qI.1 = -(qI.1 * qJ.1) := by
  rw [qI_val, qJ_val]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem qI_mul_qJ : qI * qJ = negOne * (qJ * qI) := by
  apply Subtype.ext
  rw [negOne_mul_val]
  change qI.1 * qJ.1 = -(qJ.1 * qI.1)
  rw [qJ_mul_qI_val, neg_neg]

theorem norm_trace_le (X : Matrix (Fin 2) (Fin 2) ℂ) : ‖X.trace‖ ≤ √2 * hs X := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity [hs_nonneg X]) |>.2
  rw [mul_pow, hs_sq, Real.sq_sqrt (by norm_num), hsNormSq_two, Matrix.trace_fin_two]
  have h := norm_add_le (X 0 0) (X 1 1)
  have h1 := norm_nonneg (X 0 0 + X 1 1)
  nlinarith [sq_nonneg (‖X 0 0‖ - ‖X 1 1‖), sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 0‖,
    norm_nonneg (X 0 0), norm_nonneg (X 1 1)]

theorem sq_add_one_eq (A : SUN 2) : A.1 * A.1 + 1 = A.1.trace • A.1 := by
  have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.2.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.trace_fin_two, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq]
  · linear_combination -hd
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · linear_combination -hd

theorem hs_sq_add_one_le {A B : SUN 2} {δ : ℝ} (h : hs (A.1 * B.1 + B.1 * A.1) ≤ δ) :
    hs (A.1 * A.1 + 1) ≤ δ := by
  have h1 : hs (A.1 + (B⁻¹).1 * A.1 * B.1) ≤ δ := by
    rw [← hs_mul_left B]
    refine le_of_eq_of_le (congrArg hs ?_) h
    have h2 : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, add_comm]
  have h3 : (A.1 + (B⁻¹).1 * A.1 * B.1).trace = 2 * A.1.trace := by
    rw [Matrix.trace_add, Matrix.trace_mul_cycle]
    have h2 : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [h2, Matrix.one_mul]
    ring
  have h4 := norm_trace_le (A.1 + (B⁻¹).1 * A.1 * B.1)
  rw [h3, norm_mul, Complex.norm_ofNat] at h4
  rw [sq_add_one_eq, hs_smul, hs_unitary]
  have h5 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg 2)
  rw [← mul_assoc √2 √2, h5] at h6
  linarith

/-- The averaged intertwiner with seed `s`. -/
def twine (A B s : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  s.1 - (qI * s * A).1 - (qJ * s * B).1 - (qI * qJ * s * A * B).1

theorem twine_isQuat (A B s : SUN 2) : IsQuat (twine A B s) :=
  (((SUN.isQuat _).sub (SUN.isQuat _)).sub (SUN.isQuat _)).sub (SUN.isQuat _)

theorem twine_mul_left {A B : SUN 2} (s : SUN 2) {δ : ℝ}
    (h : hs (A.1 * B.1 + B.1 * A.1) ≤ δ) :
    hs (twine A B s * A.1 - qI.1 * twine A B s) ≤ 4 * δ := by
  have hII : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qI.1 * (qI.1 * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, qI_sq, Matrix.neg_mul, Matrix.one_mul]
  have e : twine A B s * A.1 - qI.1 * twine A B s =
      -((qI * s).1 * (A.1 * A.1 + 1)) + -((qJ * s).1 * (A.1 * B.1 + B.1 * A.1)) +
        -((qI * qJ * s * A).1 * (A.1 * B.1 + B.1 * A.1)) +
          (qI * qJ * s).1 * ((A.1 * A.1 + 1) * B.1) := by
    change (s.1 - qI.1 * s.1 * A.1 - qJ.1 * s.1 * B.1 - qI.1 * qJ.1 * s.1 * A.1 * B.1) * A.1 -
      qI.1 * (s.1 - qI.1 * s.1 * A.1 - qJ.1 * s.1 * B.1 - qI.1 * qJ.1 * s.1 * A.1 * B.1) =
      -((qI.1 * s.1) * (A.1 * A.1 + 1)) + -((qJ.1 * s.1) * (A.1 * B.1 + B.1 * A.1)) +
        -((qI.1 * qJ.1 * s.1 * A.1) * (A.1 * B.1 + B.1 * A.1)) +
          (qI.1 * qJ.1 * s.1) * ((A.1 * A.1 + 1) * B.1)
    simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hII]
    abel
  have hA := hs_sq_add_one_le h
  rw [e]
  refine (hs_add_le _ _).trans ?_
  have h1 := hs_add_le (-((qI * s).1 * (A.1 * A.1 + 1)) +
    -((qJ * s).1 * (A.1 * B.1 + B.1 * A.1))) (-((qI * qJ * s * A).1 * (A.1 * B.1 + B.1 * A.1)))
  have h2 := hs_add_le (-((qI * s).1 * (A.1 * A.1 + 1)))
    (-((qJ * s).1 * (A.1 * B.1 + B.1 * A.1)))
  simp only [hs_neg, hs_mul_left, hs_mul_right] at h1 h2 ⊢
  linarith

theorem twine_mul_right {A B : SUN 2} (s : SUN 2) {δ : ℝ}
    (h : hs (A.1 * B.1 + B.1 * A.1) ≤ δ) :
    hs (twine A B s * B.1 - qJ.1 * twine A B s) ≤ 4 * δ := by
  have hJJ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qJ.1 * (qJ.1 * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, qJ_sq, Matrix.neg_mul, Matrix.one_mul]
  have hJI : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qJ.1 * (qI.1 * X) = -(qI.1 * (qJ.1 * X)) := fun X => by
    rw [← Matrix.mul_assoc, qJ_mul_qI_val, Matrix.neg_mul, Matrix.mul_assoc]
  have e : twine A B s * B.1 - qJ.1 * twine A B s =
      -((qJ * s).1 * (B.1 * B.1 + 1)) + -((qI * qJ * s * A).1 * (B.1 * B.1 + 1)) := by
    change (s.1 - qI.1 * s.1 * A.1 - qJ.1 * s.1 * B.1 - qI.1 * qJ.1 * s.1 * A.1 * B.1) * B.1 -
      qJ.1 * (s.1 - qI.1 * s.1 * A.1 - qJ.1 * s.1 * B.1 - qI.1 * qJ.1 * s.1 * A.1 * B.1) =
      -((qJ.1 * s.1) * (B.1 * B.1 + 1)) + -((qI.1 * qJ.1 * s.1 * A.1) * (B.1 * B.1 + 1))
    simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hJJ, hJI, Matrix.mul_neg]
    abel
  have hB : hs (B.1 * B.1 + 1) ≤ δ := hs_sq_add_one_le (A := B) (B := A) (by rwa [add_comm])
  have hδ : 0 ≤ δ := (hs_nonneg _).trans h
  rw [e]
  refine (hs_add_le _ _).trans ?_
  simp only [hs_neg, hs_mul_left]
  linarith

theorem sum_twine (A B : SUN 2) :
    (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = twine A B 1 + -(qI.1 * twine A B qI) +
      (-(qJ.1 * twine A B qJ) + -((qI * qJ).1 * twine A B (qI * qJ))) := by
  have hII : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qI.1 * (qI.1 * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, qI_sq, Matrix.neg_mul, Matrix.one_mul]
  have hJJ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qJ.1 * (qJ.1 * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, qJ_sq, Matrix.neg_mul, Matrix.one_mul]
  have hJI : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, qJ.1 * (qI.1 * X) = -(qI.1 * (qJ.1 * X)) := fun X => by
    rw [← Matrix.mul_assoc, qJ_mul_qI_val, Matrix.neg_mul, Matrix.mul_assoc]
  change _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) - qI.1 * 1 * A.1 - qJ.1 * 1 * B.1 -
      qI.1 * qJ.1 * 1 * A.1 * B.1) +
    -(qI.1 * (qI.1 - qI.1 * qI.1 * A.1 - qJ.1 * qI.1 * B.1 - qI.1 * qJ.1 * qI.1 * A.1 * B.1)) +
    (-(qJ.1 * (qJ.1 - qI.1 * qJ.1 * A.1 - qJ.1 * qJ.1 * B.1 - qI.1 * qJ.1 * qJ.1 * A.1 * B.1)) +
      -(qI.1 * qJ.1 * (qI.1 * qJ.1 - qI.1 * (qI.1 * qJ.1) * A.1 - qJ.1 * (qI.1 * qJ.1) * B.1 -
        qI.1 * qJ.1 * (qI.1 * qJ.1) * A.1 * B.1)))
  simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hII, hJJ, hJI,
    Matrix.mul_neg, Matrix.neg_mul, qI_sq, qJ_sq, neg_neg]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  abel

/-- An almost anticommuting pair is almost conjugate to the standard one. -/
theorem exists_conj_standard {A B : SUN 2} {δ : ℝ} (h : sd (A * B) (negOne * (B * A)) ≤ δ) :
    ∃ g : SUN 2, sd (g * A * g⁻¹) qI ≤ 4 * δ ∧ sd (g * B * g⁻¹) qJ ≤ 4 * δ := by
  have h' : hs (A.1 * B.1 + B.1 * A.1) ≤ δ := by
    refine le_of_eq_of_le (congrArg hs ?_) h
    rw [negOne_mul_val, sub_neg_eq_add]
    rfl
  have h2 : 0 < √2 := by positivity
  obtain ⟨s, hs1⟩ : ∃ s, √2 ≤ hs (twine A B s) := by
    by_contra hcon
    push Not at hcon
    have h4 := congrArg hs (sum_twine A B)
    rw [hs_smul, show (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : SUN 2).1 from rfl, hs_unitary] at h4
    have h5 := hs_add_le (twine A B 1 + -(qI.1 * twine A B qI))
      (-(qJ.1 * twine A B qJ) + -((qI * qJ).1 * twine A B (qI * qJ)))
    have h6 := hs_add_le (twine A B 1) (-(qI.1 * twine A B qI))
    have h7 := hs_add_le (-(qJ.1 * twine A B qJ)) (-((qI * qJ).1 * twine A B (qI * qJ)))
    simp only [hs_neg, hs_mul_left, Complex.norm_ofNat] at h4 h5 h6 h7
    linarith [hcon 1, hcon qI, hcon qJ, hcon (qI * qJ)]
  set H := twine A B s with hH
  set r : ℝ := hs H / √2 with hr
  have hr1 : 1 ≤ r := (one_le_div h2).mpr hs1
  have hr0 : 0 < r := by linarith
  obtain ⟨g, hg⟩ := (twine_isQuat A B s).exists_smul hr0 (by
    rw [hr, div_pow, Real.sq_sqrt (by norm_num), hs_sq, (twine_isQuat A B s).hsNormSq_eq]
    ring)
  have key : ∀ X Y : SUN 2, hs (H * X.1 - Y.1 * H) ≤ 4 * δ → sd (g * X * g⁻¹) Y ≤ 4 * δ := by
    intro X Y hXY
    rw [← sd_mul_right _ _ g, inv_mul_cancel_right]
    have e : H * X.1 - Y.1 * H = (r : ℂ) • ((g * X).1 - (Y * g).1) := by
      rw [hH, hg, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
      rfl
    rw [e, hs_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hXY
    exact le_trans (le_mul_of_one_le_left (hs_nonneg _) hr1) hXY
  exact ⟨g, key A qI (twine_mul_left s h'), key B qJ (twine_mul_right s h')⟩

/-- An element that almost commutes with the standard pair is close to the center. -/
theorem exists_center_near {P : SUN 2} {δ : ℝ} (hI : sd (P * qI) (qI * P) ≤ δ)
    (hJ : sd (P * qJ) (qJ * P) ≤ δ) : ∃ z : ZMod 2, sd P (center z) ≤ δ := by
  obtain ⟨h11, h01⟩ := SUN.isQuat P
  have hδ : 0 ≤ δ := (sd_nonneg _ _).trans hI
  have hI2 : hsNormSq (P.1 * qI.1 - qI.1 * P.1) ≤ δ ^ 2 := by
    rw [← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) hI 2
  have hJ2 : hsNormSq (P.1 * qJ.1 - qJ.1 * P.1) ≤ δ ^ 2 := by
    rw [← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) hJ 2
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hU : (P.1 0 0).re ^ 2 + (P.1 0 0).im ^ 2 + ((P.1 1 0).re ^ 2 + (P.1 1 0).im ^ 2) = 1 := by
    have h1 := (SUN.isQuat P).hsNormSq_eq
    rw [hsNormSq_unitary P.2.1, Fintype.card_fin, hn, hn] at h1
    push_cast at h1
    linarith
  rw [hsNormSq_two, qI_val] at hI2
  rw [hsNormSq_two, qJ_val] at hJ2
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h11, h01, hn,
    Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im] at hI2 hJ2
  have htr : P.1.trace.re = 2 * (P.1 0 0).re := by
    rw [Matrix.trace_fin_two, h11, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hx1 : (P.1 0 0).re ≤ 1 := by nlinarith
  have hx2 : -1 ≤ (P.1 0 0).re := by nlinarith
  rcases le_total 0 (P.1 0 0).re with hx | hx
  · refine ⟨0, abs_le_of_sq_le_sq' ?_ hδ |>.2⟩
    rw [center_zero, sd_sq_one, htr]
    nlinarith
  · refine ⟨1, abs_le_of_sq_le_sq' ?_ hδ |>.2⟩
    rw [center_one, ← sd_mul_left negOne, negOne_mul_negOne, sd_sq_one, negOne_mul_val,
      Matrix.trace_neg, Complex.neg_re, htr]
    nlinarith

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
