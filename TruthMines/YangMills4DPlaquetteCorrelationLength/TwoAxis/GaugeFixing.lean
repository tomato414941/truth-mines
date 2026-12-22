module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.CovariantLaplacian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# Evaluation of the Gaussian lattice gauge integral

The Gaussian integral with a gauge-fixing weight does not depend on the weight.  With the
divergence as gauge condition it is `C ^ (3 V) / det Δ`, where `Δ` is the covariant Laplacian of the
flat field on the `V` lattice sites and `C` is a universal constant.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Average of a weight over infinitesimal gauge transformations. -/
noncomputable def gaugeMean (ψ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞) (y : Link4D L → Fin 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ φ : Site4D L → Fin 3 → ℝ, ψ (y + gaugeShift φ)

omit [∀ μ, NeZero (L μ)] in
theorem gaugeShift_add (φ χ : Site4D L → Fin 3 → ℝ) :
    gaugeShift (φ + χ) = gaugeShift φ + gaugeShift χ := by
  funext e c
  simp only [gaugeShift, transport, Pi.add_apply, Pi.sub_apply]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem gaugeShift_neg (φ : Site4D L → Fin 3 → ℝ) : gaugeShift (-φ) = -gaugeShift φ := by
  funext e c
  simp only [gaugeShift, transport, Pi.neg_apply, Pi.sub_apply]
  ring

theorem gaugeMean_gaugeShift (ψ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞) (y : Link4D L → Fin 3 → ℝ)
    (φ : Site4D L → Fin 3 → ℝ) : gaugeMean ψ (y + gaugeShift φ) = gaugeMean ψ y := by
  have h := lintegral_add_left_eq_self (μ := (volume : Measure (Site4D L → Fin 3 → ℝ)))
    (fun χ => ψ (y + gaugeShift χ)) φ
  refine Eq.trans (lintegral_congr fun χ => ?_) h
  rw [gaugeShift_add, add_assoc]

theorem measurable_gaugeShift_pair {ψ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable fun p : (Link4D L → Fin 3 → ℝ) × (Site4D L → Fin 3 → ℝ) =>
      ψ (p.1 + gaugeShift p.2) :=
  hψ.comp (continuous_fst.add (continuous_gaugeShift.comp continuous_snd)).measurable

theorem measurable_gaugeMean {ψ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (gaugeMean ψ) :=
  (measurable_gaugeShift_pair hψ).lintegral_prod_right'

/-- **Independence of the gauge-fixing weight.** -/
theorem gauge_independence {Q ψ₁ ψ₂ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞} (hQ : Measurable Q)
    (h1 : Measurable ψ₁) (h2 : Measurable ψ₂) (hQg : ∀ y φ, Q (y + gaugeShift φ) = Q y)
    (hn1 : ∀ y, gaugeMean ψ₁ y ≠ 0 ∧ gaugeMean ψ₁ y ≠ ∞)
    (hn2 : ∀ y, gaugeMean ψ₂ y ≠ 0 ∧ gaugeMean ψ₂ y ≠ ∞) :
    ∫⁻ y, Q y / gaugeMean ψ₁ y * ψ₁ y = ∫⁻ y, Q y / gaugeMean ψ₂ y * ψ₂ y := by
  let R : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞ := fun y =>
    Q y * (gaugeMean ψ₁ y)⁻¹ * (gaugeMean ψ₂ y)⁻¹
  have hR : Measurable R := (hQ.mul (measurable_gaugeMean h1).inv).mul (measurable_gaugeMean h2).inv
  have hRg : ∀ y φ, R (y + gaugeShift φ) = R y := fun y φ => by
    simp only [R, hQg, gaugeMean_gaugeShift]
  have hsection : ∀ {ψ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞} (_ : Measurable ψ)
      (y : Link4D L → Fin 3 → ℝ), Measurable fun φ : Site4D L → Fin 3 → ℝ =>
        ψ (y + gaugeShift φ) := fun hψ y =>
    (measurable_gaugeShift_pair hψ).comp measurable_prodMk_left
  have key : ∀ {ψ χ : (Link4D L → Fin 3 → ℝ) → ℝ≥0∞} (_ : Measurable ψ) (_ : Measurable χ),
      ∫⁻ y, R y * ψ y * gaugeMean χ y =
        ∫⁻ φ : Site4D L → Fin 3 → ℝ, ∫⁻ y, R y * ψ y * χ (y + gaugeShift φ) := by
    intro ψ χ hψ hχ
    have h3 : ∀ y, R y * ψ y * gaugeMean χ y =
        ∫⁻ φ : Site4D L → Fin 3 → ℝ, R y * ψ y * χ (y + gaugeShift φ) := fun y =>
      (lintegral_const_mul _ (hsection hχ y)).symm
    rw [lintegral_congr h3, lintegral_lintegral_swap]
    exact (((hR.mul hψ).comp measurable_fst).mul (measurable_gaugeShift_pair hχ)).aemeasurable
  have hswap : ∫⁻ φ : Site4D L → Fin 3 → ℝ, ∫⁻ y, R y * ψ₁ y * ψ₂ (y + gaugeShift φ) =
      ∫⁻ φ : Site4D L → Fin 3 → ℝ, ∫⁻ y, R y * ψ₂ y * ψ₁ (y + gaugeShift φ) := by
    have h3 := lintegral_neg_eq_self (μ := (volume : Measure (Site4D L → Fin 3 → ℝ)))
      (fun φ => ∫⁻ y, R y * ψ₁ y * ψ₂ (y + gaugeShift φ))
    rw [← h3]
    refine lintegral_congr fun φ => ?_
    have h4 := lintegral_add_right_eq_self (μ := (volume : Measure (Link4D L → Fin 3 → ℝ)))
      (fun y => R y * ψ₁ y * ψ₂ (y + gaugeShift (-φ))) (gaugeShift φ)
    rw [← h4]
    refine lintegral_congr fun y => ?_
    rw [hRg, gaugeShift_neg, add_neg_cancel_right]
    ring
  have hl : ∀ y, Q y / gaugeMean ψ₁ y * ψ₁ y = R y * ψ₁ y * gaugeMean ψ₂ y := fun y => by
    have h3 := ENNReal.inv_mul_cancel (hn2 y).1 (hn2 y).2
    calc _ = Q y * (gaugeMean ψ₁ y)⁻¹ * ψ₁ y * ((gaugeMean ψ₂ y)⁻¹ * gaugeMean ψ₂ y) := by
          rw [h3, mul_one, div_eq_mul_inv]
      _ = _ := by simp only [R]; ring
  have hr : ∀ y, Q y / gaugeMean ψ₂ y * ψ₂ y = R y * ψ₂ y * gaugeMean ψ₁ y := fun y => by
    have h3 := ENNReal.inv_mul_cancel (hn1 y).1 (hn1 y).2
    calc _ = Q y * (gaugeMean ψ₂ y)⁻¹ * ψ₂ y * ((gaugeMean ψ₁ y)⁻¹ * gaugeMean ψ₁ y) := by
          rw [h3, mul_one, div_eq_mul_inv]
      _ = _ := by simp only [R]; ring
  rw [lintegral_congr hl, lintegral_congr hr, key h1 h2, key h2 h1, hswap]

/-- The covariant Laplacian is coercive. -/
theorem algSq_le_covLaplacian (φ : Site4D L → Fin 3 → ℝ) :
    algSq φ ≤ stabConst L * fieldInner φ (covLaplacian L φ) := by
  have h1 := gaugeWeight_le (L := L) one_pos 0 φ
  have h2 : algSq (0 : Link4D L → Fin 3 → ℝ) = 0 := by simp [algSq]
  rw [h2, mul_zero, Real.exp_zero, one_mul, one_mul, ENNReal.ofReal_le_ofReal_iff
    (Real.exp_nonneg _), Real.exp_le_exp, neg_le_neg_iff, zero_add, one_div,
    inv_mul_le_iff₀ stabConst_pos] at h1
  refine h1.trans_eq ?_
  rw [fieldInner_covLaplacian]
  congr 1
  change ∑ e : Link4D L, ∑ c, gaugeShift φ e c ^ 2 = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem covLaplacian_injective : Function.Injective (covLaplacian L) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ => ?_
  have h1 := algSq_le_covLaplacian φ
  rw [hφ] at h1
  have h2 : fieldInner φ 0 = 0 := by simp [fieldInner]
  rw [h2, mul_zero] at h1
  have h3 : ∀ x, ∑ c, φ x c ^ 2 = 0 := fun x => by
    refine le_antisymm (le_trans ?_ h1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.single_le_sum (f := fun x => ∑ c, φ x c ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  funext x c
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (φ x c)).mp (h3 x) c
    (Finset.mem_univ c)
  exact pow_eq_zero_iff two_ne_zero |>.mp h4

/-- The square root of the covariant Laplacian, up to a rotation. -/
theorem exists_sqrt_covLaplacian (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    ∃ B : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ),
      (∀ φ, algSq (B φ) = fieldInner φ (covLaplacian L φ)) ∧
        LinearMap.det B ^ 2 = LinearMap.det (covLaplacian L) := by
  let e : (Site4D L → Fin 3 → ℝ) ≃ₗ[ℝ] (Site4D L × Fin 3 → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Site4D L) (Fin 3)).symm
  have he : ∀ f g : Site4D L → Fin 3 → ℝ, dotProduct (e f) (e g) = fieldInner f g := by
    intro f g
    rw [dotProduct, Fintype.sum_prod_type]
    rfl
  let A : (Site4D L × Fin 3 → ℝ) →ₗ[ℝ] (Site4D L × Fin 3 → ℝ) :=
    e.toLinearMap ∘ₗ covLaplacian L ∘ₗ e.symm.toLinearMap
  let P := LinearMap.toMatrix' A
  have hP : ∀ v, P.mulVec v = e (covLaplacian L (e.symm v)) := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hPd : ∀ v w, dotProduct v (P.mulVec w) =
      fieldInner (e.symm v) (covLaplacian L (e.symm w)) := fun v w => by
    rw [hP, ← he, e.apply_symm_apply]
  have hPs : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · refine Matrix.ext fun i j => ?_
      have h1 : ∀ i j, P i j = dotProduct (Pi.single i 1) (P.mulVec (Pi.single j 1)) := by
        intro i j
        rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
        rfl
      rw [Matrix.conjTranspose_apply, star_trivial, h1, h1, hPd, hPd, covLaplacian_symm,
        fieldInner_comm]
    · rw [star_trivial, hPd, fieldInner_covLaplacian]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Site4D L × Fin 3) (Site4D L × Fin 3) ℝ, P = C.conjTranspose * C := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPs.nonneg
  refine ⟨e.symm.toLinearMap ∘ₗ Matrix.toLin' C ∘ₗ e.toLinearMap, fun φ => ?_, ?_⟩
  · have h1 := hPd (e φ) (e φ)
    rw [e.symm_apply_apply] at h1
    rw [← h1, hC, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose, ← fieldInner_self,
      ← he]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, Matrix.toLin'_apply]
  · have h1 : LinearMap.det (e.symm.toLinearMap ∘ₗ Matrix.toLin' C ∘ₗ e.toLinearMap) = C.det := by
      have h := LinearMap.det_conj (Matrix.toLin' C) e.symm
      rw [LinearMap.det_toLin'] at h
      exact h
    have h2 : LinearMap.det (covLaplacian L) = P.det := by
      rw [LinearMap.det_toMatrix']
      exact (LinearMap.det_conj (covLaplacian L) e).symm
    rw [h1, h2, hC, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]

theorem det_covLaplacian_ne_zero : LinearMap.det (covLaplacian L) ≠ 0 := by
  have h1 : LinearMap.ker (covLaplacian L) = ⊥ := LinearMap.ker_eq_bot.mpr covLaplacian_injective
  exact ((LinearMap.isUnit_iff_ker_eq_bot _).mpr h1).map (LinearMap.det) |>.ne_zero

theorem det_covLaplacian_pos : 0 < LinearMap.det (covLaplacian L) := by
  obtain ⟨B, -, hB⟩ := exists_sqrt_covLaplacian L
  refine lt_of_le_of_ne (hB ▸ sq_nonneg _) (Ne.symm det_covLaplacian_ne_zero)

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
