module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.QuaternionPairs
import TruthMines.YangMills4DPlaquetteCorrelationLength.TileTreeGaugeAndEntropy

/-!
# Exponential coordinates on `SU(2)` in the Pauli basis

The local Haar chart of `SU(N)` is transported to the orthonormal Pauli basis of the traceless
Hermitian `2 × 2` matrices, in which conjugation by `qI` and `qJ` is diagonal.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

/-- The Hermitian matrix with Pauli coordinates `y`, normalized to Hilbert–Schmidt norm `|y|`. -/
noncomputable def pauliAlg (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((√2)⁻¹ : ℝ) : ℂ) • !![(y 2 : ℂ), y 0 - Complex.I * y 1; y 0 + Complex.I * y 1, -(y 2 : ℂ)]

theorem pauliAlg_add (x y : Fin 3 → ℝ) : pauliAlg (x + y) = pauliAlg x + pauliAlg y := by
  unfold pauliAlg
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pauliAlg_smul (c : ℝ) (y : Fin 3 → ℝ) : pauliAlg (c • y) = (c : ℂ) • pauliAlg y := by
  unfold pauliAlg
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pauliAlg_isHermitian (y : Fin 3 → ℝ) : (pauliAlg y).IsHermitian := by
  unfold pauliAlg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

theorem pauliAlg_trace (y : Fin 3 → ℝ) : (pauliAlg y).trace = 0 := by
  simp [pauliAlg, Matrix.trace_fin_two]

theorem hsNormSq_pauliAlg (y : Fin 3 → ℝ) : hsNormSq (pauliAlg y) = ∑ a, y a ^ 2 := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [pauliAlg, hsNormSq_smul, hsNormSq_two, Fin.sum_univ_three, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [hn, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Pauli coordinates to the coordinates used in `sunExpCoord`. -/
noncomputable def pauliCoord : (Fin 3 → ℝ) →ₗ[ℝ] (Fin (2 ^ 2 - 1) → ℝ) where
  toFun y a := (hsInner (suFinBasis 2 a) (pauliAlg y)).re
  map_add' x y := by
    funext a
    rw [pauliAlg_add, hsInner_add_right, Complex.add_re, Pi.add_apply]
  map_smul' c y := by
    funext a
    rw [pauliAlg_smul, hsInner_smul_right, Complex.re_ofReal_mul]
    rfl

theorem suAlgOfCoord_pauliCoord (y : Fin 3 → ℝ) : suAlgOfCoord 2 (pauliCoord y) = pauliAlg y :=
  (suFinBasis_expand_of_isHermitian_of_trace_eq_zero (by norm_num) (pauliAlg_isHermitian y)
    (pauliAlg_trace y)).symm

theorem sum_sq_pauliCoord (y : Fin 3 → ℝ) : ∑ a, pauliCoord y a ^ 2 = ∑ a, y a ^ 2 := by
  rw [← hsNormSq_suAlgOfCoord (by norm_num), suAlgOfCoord_pauliCoord, hsNormSq_pauliAlg]

theorem pauliCoord_injective : Function.Injective pauliCoord := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have h := sum_sq_pauliCoord y
  rw [hy] at h
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  funext a
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (y a)).mp h.symm a
    (Finset.mem_univ a)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h1

/-- `pauliCoord` as a linear equivalence. -/
noncomputable def pauliEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin (2 ^ 2 - 1) → ℝ) :=
  LinearMap.linearEquivOfInjective pauliCoord pauliCoord_injective (by simp)

@[simp] theorem pauliEquiv_apply (y : Fin 3 → ℝ) : pauliEquiv y = pauliCoord y := rfl

theorem measurePreserving_pauliCoord : MeasurePreserving pauliCoord := by
  let T : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ 2 - 1)) :=
    { toFun := fun y => WithLp.toLp 2 (pauliCoord (WithLp.ofLp y))
      map_add' := fun x y => by simp
      map_smul' := fun c y => by simp
      norm_map' := fun y => by
        change ‖WithLp.toLp 2 (pauliCoord (WithLp.ofLp y))‖ = ‖y‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [sum_sq_pauliCoord] }
  let T' : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ 2 - 1)) :=
    T.toLinearIsometryEquiv (by simp)
  have h := (PiLp.volume_preserving_ofLp (Fin (2 ^ 2 - 1))).comp
    (T'.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))
  exact h

/-- Exponential coordinates in the Pauli basis: `exp (i pauliAlg y)`. -/
noncomputable def pauliExp (y : Fin 3 → ℝ) : SUN 2 := sunExpCoord one_le_two (pauliCoord y)

theorem pauliExp_smul_val (t : ℝ) (y : Fin 3 → ℝ) :
    (pauliExp (t • y)).1 = unitaryExp (pauliAlg y) t := by
  change unitaryExp (suAlgOfCoord 2 (pauliCoord (t • y))) 1 = _
  rw [suAlgOfCoord_pauliCoord, pauliAlg_smul]
  unfold unitaryExp
  congr 1
  rw [one_smul, smul_comm]
  rfl

theorem sd_pauliExp_le (y : Fin 3 → ℝ) : sd (pauliExp y) 1 ^ 2 ≤ ∑ a, y a ^ 2 := by
  rw [sd, hs_sq, ← sum_sq_pauliCoord]
  exact hsNormSq_sunExpCoord_sub_one_le one_le_two _

theorem sum_sq_le_sd_pauliExp {y : Fin 3 → ℝ} (hy : ∑ a, y a ^ 2 ≤ 1) :
    ∑ a, y a ^ 2 ≤ 12 * sd (pauliExp y) 1 ^ 2 := by
  rw [sd, hs_sq, ← sum_sq_pauliCoord]
  exact normSq_le_twelve_mul_hsNormSq_sunExpCoord_sub_one one_le_two
    ((sum_sq_pauliCoord y).le.trans hy)

/-- The local Haar chart in the Pauli basis. -/
theorem exists_pauliChart : ∃ (r δ c : ℝ) (V : Set (SUN 2)) (Φ : SUN 2 → (Fin 3 → ℝ))
    (j : (Fin 3 → ℝ) → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧ 0 < c ∧ MeasurableSet V ∧ Measurable Φ ∧
      Continuous j ∧ Continuous pauliExp ∧ j 0 = 1 ∧ (∀ U : SUN 2, sd U 1 < δ → U ∈ V) ∧
      (∀ U ∈ V, ∑ a, Φ U a ^ 2 < r ^ 2) ∧
      (∀ y : Fin 3 → ℝ, ∑ a, y a ^ 2 < r ^ 2 →
        pauliExp y ∈ V ∧ Φ (pauliExp y) = y ∧ 0 ≤ j y ∧ j y ≤ 3 / 2) ∧
      ∀ F : SUN 2 → ℝ≥0∞, Measurable F → ∫⁻ U in V, F U ∂(sunHaar 2) =
        ENNReal.ofReal c * ∫⁻ y in {y : Fin 3 → ℝ | ∑ a, y a ^ 2 < r ^ 2},
          ENNReal.ofReal (j y) * F (pauliExp y) := by
  obtain ⟨r, δ, c, C, V, Φ, j, hr, hr1, hδ, hc, hC, hV, h1V, hΦ, hj, hball, hB, hVB, hjb, hint⟩ :=
    exists_sunHaar_localChart (N := 2) le_rfl
  have hT : Continuous pauliCoord := pauliCoord.continuous_of_finiteDimensional
  have hT' : Continuous pauliEquiv.symm := pauliEquiv.symm.toLinearMap.continuous_of_finiteDimensional
  have hsm : ∀ y : Fin 3 → ℝ, ∑ a, y a ^ 2 < r ^ 2 → ∑ a, pauliCoord y a ^ 2 < r ^ 2 := fun y hy =>
    (sum_sq_pauliCoord y).trans_lt hy
  refine ⟨r, δ, c, V, fun U => pauliEquiv.symm (Φ U), fun y => j (pauliCoord y), hr, hr1, hδ, hc,
    hV.measurableSet, hT'.measurable.comp hΦ.measurable, hj.comp hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_sunExpCoord one_le_two).comp hT
  · have h0 := (hjb 0 (by simpa using pow_pos hr 2)).2.2.2
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h0
    change j (pauliCoord 0) = 1
    rw [map_zero]
    linarith [abs_nonpos_iff.mp h0]
  · intro U hU
    refine hball U ?_
    have h := hs_sq (U.1 - 1)
    rw [← h]
    exact pow_lt_pow_left₀ hU (hs_nonneg _) two_ne_zero
  · intro U hU
    rw [← sum_sq_pauliCoord, ← pauliEquiv_apply, pauliEquiv.apply_symm_apply]
    exact (hVB U hU).1
  · intro y hy
    have h1 := hB _ (hsm y hy)
    have h2 := hjb _ (hsm y hy)
    refine ⟨h1.1, ?_, by linarith [h2.1], h2.2.1⟩
    change pauliEquiv.symm (Φ (sunExpCoord _ (pauliCoord y))) = y
    rw [h1.2]
    exact pauliEquiv.symm_apply_apply y
  · intro F hF
    rw [hint hF]
    congr 1
    have hB' : MeasurableSet {x : Fin (2 ^ 2 - 1) → ℝ | ∑ a, x a ^ 2 < r ^ 2} :=
      measurableSet_lt (Finset.measurable_sum _ fun a _ => (measurable_pi_apply a).pow_const 2)
        measurable_const
    have h1 := measurePreserving_pauliCoord.setLIntegral_comp_preimage hB'
      (f := fun x => ENNReal.ofReal (j x) * F (sunExpCoord one_le_two x))
      (hj.measurable.ennreal_ofReal.mul (hF.comp (continuous_sunExpCoord one_le_two).measurable))
    rw [← h1]
    have h2 : pauliCoord ⁻¹' {x : Fin (2 ^ 2 - 1) → ℝ | ∑ a, x a ^ 2 < r ^ 2} =
        {y : Fin 3 → ℝ | ∑ a, y a ^ 2 < r ^ 2} := by
      ext y
      change ∑ a, pauliCoord y a ^ 2 < r ^ 2 ↔ _
      rw [sum_sq_pauliCoord]
      rfl
    rw [h2]
    rfl

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
