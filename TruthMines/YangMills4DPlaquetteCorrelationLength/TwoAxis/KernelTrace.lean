module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CompactPositiveEigenbasis
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Eigenvalues of positive kernels and closed paths

A kernel on a compact probability space with an absolutely summable expansion
`K U V = ∑ a w * (b w U * star (b w V))`, `a w ≥ 0`, has nonnegative eigenvalues whose `T`-th powers
sum to the integral of `K` over closed paths of length `T`, for every `T ≥ 1`.  The class of such
kernels is closed under averaging over a compact group and over an involution that preserve the
kernel.  This covers transfer matrices with a Gauss law and with a projection to a fixed center
charge.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal

universe u v

/-- An absolutely summable expansion of a kernel into positive rank-one kernels. -/
def PositiveExpansion {X : Type u} [TopologicalSpace X] [CompactSpace X] (K : X → X → ℂ) : Prop :=
  ∃ (W : Type v) (_ : Countable W) (a : W → ℝ) (b : W → C(X, ℂ)), (∀ w, 0 ≤ a w) ∧
    Summable (fun w => a w * ‖b w‖ ^ 2) ∧
    ∀ U V, HasSum (fun w => (a w : ℂ) * (b w U * star (b w V))) (K U V)

namespace PositiveExpansion

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {K : X → X → ℂ}

theorem norm_term_le (a : ℝ) (ha : 0 ≤ a) (b : C(X, ℂ)) (U V : X) :
    ‖(a : ℂ) * (b U * star (b V))‖ ≤ a * ‖b‖ ^ 2 := by
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (b.norm_coe_le_norm U) (b.norm_coe_le_norm V)
    (norm_nonneg _) (norm_nonneg _)) ha

/-- The index set of an absolutely summable expansion may be taken countable. -/
theorem of_summable {W : Type v} (a : W → ℝ) (b : W → C(X, ℂ)) (ha : ∀ w, 0 ≤ a w)
    (hs : Summable (fun w => a w * ‖b w‖ ^ 2))
    (hb : ∀ U V, HasSum (fun w => (a w : ℂ) * (b w U * star (b w V))) (K U V)) :
    PositiveExpansion.{u, v} K := by
  let S : Set W := Function.support fun w => a w * ‖b w‖ ^ 2
  refine ⟨S, hs.countable_support.to_subtype, fun w => a w, fun w => b w, fun w => ha w,
    hs.subtype S, fun U V => ?_⟩
  refine (hasSum_subtype_iff_of_support_subset (f := fun w => (a w : ℂ) * (b w U * star (b w V)))
    fun w hw => ?_).mpr (hb U V)
  intro h0
  have h1 := norm_term_le _ (ha w) (b w) U V
  have h2 : a w * ‖b w‖ ^ 2 = 0 := h0
  rw [h2] at h1
  exact hw (norm_le_zero_iff.mp h1)

/-- Average over an involution that preserves the kernel. -/
theorem involution (hK : PositiveExpansion.{u, v} K) (C : C(X, X)) (hCC : ∀ U, C (C U) = U)
    (hC : ∀ U V, K (C U) (C V) = K U V) :
    PositiveExpansion.{u, v} (fun U V => (K U V + K U (C V)) / 2) := by
  obtain ⟨W, _, a, b, ha, hs, hb⟩ := hK
  refine ⟨W, inferInstance, a, fun w => (2⁻¹ : ℂ) • (b w + (b w).comp C), ha, ?_, fun U V => ?_⟩
  · refine Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _)) (fun w => ?_) hs
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (ha w)
    have h1 : ‖(b w).comp C‖ ≤ ‖b w‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun U => (b w).norm_coe_le_norm _
    calc ‖(2⁻¹ : ℂ) • (b w + (b w).comp C)‖ ≤ ‖(2⁻¹ : ℂ)‖ * ‖b w + (b w).comp C‖ := norm_smul_le _ _
      _ ≤ 2⁻¹ * (‖b w‖ + ‖b w‖) := by
        rw [show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by norm_num)
      _ = ‖b w‖ := by ring
  · have h := (((hb U V).add (hb U (C V))).add ((hb (C U) V).add (hb (C U) (C V)))).mul_left
      (4⁻¹ : ℂ)
    have h1 : K (C U) V = K U (C V) := by
      have := hC U (C V)
      rwa [hCC] at this
    rw [h1, hC] at h
    convert h using 1
    · funext w
      simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply,
        smul_eq_mul, star_mul', star_add, Complex.star_def, map_inv₀, Complex.conj_ofNat]
      ring
    · ring

/-- Average over a compact group whose action preserves the kernel. -/
theorem groupAverage [SecondCountableTopology X] {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hK : PositiveExpansion.{u, v} K) (act : C(G × X, X))
    (hact : ∀ g h U, act (g * h, U) = act (g, act (h, U)))
    (hinv : ∀ g U V, K (act (g, U)) (act (g, V)) = K U V) :
    PositiveExpansion.{u, v} (fun U V => ∫ g, K U (act (g, V)) ∂ν) := by
  obtain ⟨W, _, a, b, ha, hs, hb⟩ := hK
  have hcont : ∀ (w : W) (U : X), Continuous fun g => b w (act (g, U)) := fun w U =>
    (b w).continuous.comp (act.continuous.comp (Continuous.prodMk_left U))
  have hint : ∀ (w : W) (U : X), Integrable (fun g => b w (act (g, U))) ν := fun w U =>
    (hcont w U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B : W → C(X, ℂ) := fun w => ⟨fun U => ∫ g, b w (act (g, U)) ∂ν, by
    refine continuous_of_dominated (F := fun U g => b w (act (g, U))) (bound := fun _ => ‖b w‖)
      (fun U => (hcont w U).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun g => (b w).norm_coe_le_norm _)
      (integrable_const _) (Filter.Eventually.of_forall fun g => ?_)
    exact (b w).continuous.comp (act.continuous.comp (Continuous.prodMk_right g))⟩
  have hBn : ∀ w, ‖B w‖ ≤ ‖b w‖ := fun w => by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun U => ?_
    refine (norm_integral_le_of_norm_le_const (C := ‖b w‖)
      (Filter.Eventually.of_forall fun g => (b w).norm_coe_le_norm _)).trans ?_
    simp
  refine ⟨W, inferInstance, a, B, ha, Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _))
    (fun w => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBn w) 2) (ha w)) hs,
    fun U V => ?_⟩
  -- a double average
  have hdouble : ∀ h : G, ∫ g, K (act (h, U)) (act (g, V)) ∂ν = ∫ g, K U (act (g, V)) ∂ν := by
    intro h
    calc ∫ g, K (act (h, U)) (act (g, V)) ∂ν
        = ∫ g, K (act (h, U)) (act (h * g, V)) ∂ν :=
          (integral_mul_left_eq_self (μ := ν) (fun g => K (act (h, U)) (act (g, V))) h).symm
      _ = ∫ g, K U (act (g, V)) ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp only [hact, hinv]
  have hrow : ∀ h : G, HasSum (fun w => (a w : ℂ) * (b w (act (h, U)) * star (B w V)))
      (∫ g, K U (act (g, V)) ∂ν) := by
    intro h
    have hsum := hasSum_integral_of_dominated_convergence (μ := ν)
      (F := fun w g => (a w : ℂ) * (b w (act (h, U)) * star (b w (act (g, V)))))
      (f := fun g => K (act (h, U)) (act (g, V)))
      (bound := fun w _ => a w * ‖b w‖ ^ 2)
      (fun w => (continuous_const.mul (continuous_const.mul
        (hcont w V).star)).aestronglyMeasurable)
      (fun w => Filter.Eventually.of_forall fun g => norm_term_le _ (ha w) _ _ _)
      (Filter.Eventually.of_forall fun _ => hs) (integrable_const _)
      (Filter.Eventually.of_forall fun g => hb _ _)
    rw [hdouble h] at hsum
    convert hsum using 1
    funext w
    rw [integral_const_mul, integral_const_mul]
    congr 2
    exact (integral_conj (f := fun g => b w (act (g, V)))).symm
  have hsum := hasSum_integral_of_dominated_convergence (μ := ν)
    (F := fun w h => (a w : ℂ) * (b w (act (h, U)) * star (B w V)))
    (f := fun _ => ∫ g, K U (act (g, V)) ∂ν)
    (bound := fun w _ => a w * ‖b w‖ ^ 2)
    (fun w => (continuous_const.mul ((hcont w U).mul continuous_const)).aestronglyMeasurable)
    (fun w => Filter.Eventually.of_forall fun h => by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha w), sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((b w).norm_coe_le_norm _)
        (((B w).norm_coe_le_norm V).trans (hBn w)) (norm_nonneg _) (norm_nonneg _)) (ha w))
    (Filter.Eventually.of_forall fun _ => hs) (integrable_const _)
    (Filter.Eventually.of_forall fun h => hrow h)
  simp only [integral_const, probReal_univ, one_smul] at hsum
  convert hsum using 1
  funext w
  rw [integral_const_mul, integral_mul_const]
  rfl

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Trace formula.**  The kernel has nonnegative eigenvalues whose `T`-th powers sum to its
integral over closed paths of length `T`, for every `T ≥ 1`. -/
theorem exists_eigenvalues (μ : Measure X) [IsProbabilityMeasure μ]
    (hK : PositiveExpansion.{u, v} K) :
    ∃ (ι : Type u) (ev : ι → ℝ), (∀ j, 0 ≤ ev j) ∧ ∀ (T : ℕ) [NeZero T],
      HasSum (fun j => ((ev j ^ T : ℝ) : ℂ))
        (∫ z : ZMod T → X, ∏ i, K (z i) (z (i + 1)) ∂(Measure.pi fun _ => μ)) := by
  obtain ⟨W, _, a, b, ha, hs, hb⟩ := hK
  let J : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
  have hJ : ∀ f g : C(X, ℂ), ⟪J f, J g⟫_ℂ = ∫ x, star (f x) * g x ∂μ := by
    intro f g
    rw [ContinuousMap.inner_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.star_def]
    ring
  have hJn : ∀ f : C(X, ℂ), ‖J f‖ ≤ ‖J‖ * ‖f‖ := fun f => J.le_opNorm f
  -- the kernel as a continuous function
  have hKs : Summable fun w => (a w : ℂ) • outerKernel (b w) := by
    refine Summable.of_norm_bounded hs fun w => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (ha w) (sq_nonneg _))).mpr fun z => ?_
    exact norm_term_le _ (ha w) _ _ _
  set Kc : C(X × X, ℂ) := ∑' w, (a w : ℂ) • outerKernel (b w) with hKc
  have hKcs : HasSum (fun w => (a w : ℂ) • outerKernel (b w)) Kc := hKs.hasSum
  have hKcK : ∀ U V, Kc (U, V) = K U V := by
    intro U V
    have h := ((ContinuousMap.evalCLM ℂ (U, V)).hasSum hKcs)
    exact h.unique (hb U V)
  -- the operator
  have hm : Summable (fun w => a w * ‖J (b w)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun w => mul_nonneg (ha w) (sq_nonneg _)) (fun w => ?_)
      (hs.mul_left (‖J‖ ^ 2))
    calc a w * ‖J (b w)‖ ^ 2 ≤ a w * (‖J‖ * ‖b w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hJn _) 2) (ha w)
      _ = ‖J‖ ^ 2 * (a w * ‖b w‖ ^ 2) := by ring
  have hTs : Summable fun w => (a w : ℂ) • rankOne ℂ (J (b w)) (J (b w)) := by
    refine Summable.of_norm_bounded hm fun w => ?_
    rw [norm_smul, norm_rankOne, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha w), sq]
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ∑' w, (a w : ℂ) • rankOne ℂ (J (b w)) (J (b w)) with hT
  have hTsum : HasSum (fun w => (a w : ℂ) • rankOne ℂ (J (b w)) (J (b w))) T := hTs.hasSum
  have hfin : ∀ s : Finset W,
      IsCompactOperator (⇑(∑ w ∈ s, (a w : ℂ) • rankOne ℂ (J (b w)) (J (b w)))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert w s hw ih =>
      rw [Finset.sum_insert hw]
      refine IsCompactOperator.add (IsCompactOperator.smul ?_ (a w : ℂ)) ih
      have h1 : IsCompactOperator (id ∘ innerSL ℂ (J (b w))) :=
        (isCompactOperator_id (E := ℂ)).comp_clm (innerSL ℂ (J (b w)))
      exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (J (b w)))
  have hTcomp : IsCompactOperator T :=
    isCompactOperator_of_tendsto hTsum (Filter.Eventually.of_forall hfin)
  have hTpos : T.IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff_complex T).mpr fun x => ?_
    have h1 := (innerSL ℂ x).hasSum ((ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) x).hasSum hTsum)
    have h2 : ∀ w, innerSL ℂ x (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) x
        ((a w : ℂ) • rankOne ℂ (J (b w)) (J (b w)))) =
        ((a w * ‖⟪J (b w), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      simp only [ContinuousLinearMap.apply_apply, rankOne_apply,
        map_smul, innerSL_apply_apply, smul_eq_mul]
      rw [← inner_conj_symm x (J (b w)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp only [h2] at h1
    have h3 : ⟪x, T x⟫_ℂ = ((∑' w, a w * ‖⟪J (b w), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact h1.tsum_eq.symm
    have h4 : ⟪T x, x⟫_ℂ = ((∑' w, a w * ‖⟪J (b w), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, h3, Complex.conj_ofReal]
    rw [h4]
    exact ⟨by simp, by
      rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
      exact tsum_nonneg fun w => mul_nonneg (ha w) (sq_nonneg _)⟩
  obtain ⟨ι, e, ev, hev, heig⟩ := exists_hilbertBasis_eigenvectors_of_isCompact_isPositive
    hTcomp hTpos
  -- the operator on continuous functions
  have hAs : ∀ f : C(X, ℂ), Summable fun w => ((a w : ℂ) * ⟪J (b w), J f⟫_ℂ) • b w := by
    intro f
    refine Summable.of_norm_bounded (hs.mul_left (‖J‖ ^ 2 * ‖f‖)) fun w => ?_
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha w)]
    have h1 : ‖⟪J (b w), J f⟫_ℂ‖ ≤ (‖J‖ * ‖b w‖) * (‖J‖ * ‖f‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hJn _) (hJn _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc a w * ‖⟪J (b w), J f⟫_ℂ‖ * ‖b w‖
        ≤ a w * ((‖J‖ * ‖b w‖) * (‖J‖ * ‖f‖)) * ‖b w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (ha w)) (norm_nonneg _)
      _ = ‖J‖ ^ 2 * ‖f‖ * (a w * ‖b w‖ ^ 2) := by ring
  let A : C(X, ℂ) → C(X, ℂ) := fun f => ∑' w, ((a w : ℂ) * ⟪J (b w), J f⟫_ℂ) • b w
  have hJA : ∀ f, J (A f) = T (J f) := by
    intro f
    have h1 := J.hasSum (hAs f).hasSum
    have h2 := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (J f)).hasSum hTsum
    have h3 : ∀ w, J (((a w : ℂ) * ⟪J (b w), J f⟫_ℂ) • b w) =
        ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (J f)
          ((a w : ℂ) • rankOne ℂ (J (b w)) (J (b w))) := by
      intro w
      rw [map_smul, mul_smul]
      rfl
    simp only [h3] at h1
    exact h1.unique h2
  have hA : ∀ (f : C(X, ℂ)) (u : X), A f u = ∫ v, Kc (u, v) * f v ∂μ := by
    intro f u
    have h1 := (ContinuousMap.evalCLM ℂ u).hasSum (hAs f).hasSum
    have h2 := hasSum_integral_of_dominated_convergence (μ := μ)
      (F := fun w v => (a w : ℂ) * (b w u * star (b w v)) * f v)
      (f := fun v => Kc (u, v) * f v)
      (bound := fun w _ => a w * ‖b w‖ ^ 2 * ‖f‖)
      (fun w => ((continuous_const.mul (continuous_const.mul (b w).continuous.star)).mul
        f.continuous).aestronglyMeasurable)
      (fun w => Filter.Eventually.of_forall fun v => by
        rw [norm_mul]
        exact mul_le_mul (norm_term_le _ (ha w) _ _ _) (f.norm_coe_le_norm v) (norm_nonneg _)
          (mul_nonneg (ha w) (sq_nonneg _)))
      (Filter.Eventually.of_forall fun _ => hs.mul_right _) (integrable_const _)
      (Filter.Eventually.of_forall fun v => by
        rw [hKcK]; exact (hb u v).mul_right (f v))
    refine h1.unique ?_
    convert h2 using 1
    funext w
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, hJ]
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only []
    ring
  have hJiter : ∀ (n : ℕ) (f : C(X, ℂ)), J (A^[n] f) = (T ^ n) (J f) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Function.iterate_succ_apply', hJA, ih, pow_succ', mul_apply_eq_comp]
  refine ⟨ι, ev, hev, fun N _ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  have htr := closedPath_hasSum_diagonal μ Kc A hA a b (fun w => J (b w)) ha hm hKcs T hTsum n
    (fun w => by rw [← hJiter, hJ]) e
  have hpath : (∫ z : ZMod (n + 1) → X, ∏ i, K (z i) (z (i + 1)) ∂(Measure.pi fun _ => μ)) =
      ∫ z : Fin (n + 1) → X, (∏ i : Fin n, Kc (z i.castSucc, z i.succ)) * Kc (z (Fin.last n), z 0)
         ∂(Measure.pi fun _ => μ) := by
    rw [← integral_zmod_closedPath μ (fun z => Kc z) n]
    simp only [hKcK]
  rw [hpath]
  convert htr using 1
  funext j
  have hpow : ∀ m : ℕ, (T ^ m) (e j) = ((ev j ^ m : ℝ) : ℂ) • e j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul]
      congr 1
      push_cast
      ring
  rw [hpow, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
  simp

end PositiveExpansion

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
