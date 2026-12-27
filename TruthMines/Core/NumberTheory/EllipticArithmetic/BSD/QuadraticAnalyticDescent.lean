module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticCorrectedContinuation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.QuadraticIntegralPresentation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.WeakPredicates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.AnalyticGerm
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.ShaBaseChange

/-! # Quadratic central-order additivity and genuine WeakBSD descent

The corrected Euler identity is unconditional and holds for every caller's
short model and quadratic square root. Meromorphic continuation of the
known functions is required only for statements about their central orders.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open NumberField WeierstrassCurve IntermediateField Module
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- For an arbitrary given quadratic presentation, the genuine L-series
factorization holds on the Hasse half-plane with an explicit meromorphic
factor that is an analytic unit throughout the central half-plane.
All denominator clearing and Weierstrass scaling are internal. -/
theorem actual_quadratic_euler_correction
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : letI := incAlg hKL; s^2 = algebraMap K L e) (hsg : g s = -s) :
    letI := incAlg hKL
    ∃ Q : ℂ → ℂ, Meromorphic Q ∧
      (∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0) ∧
      ∀ z : ℂ, (3:ℝ)/2 < z.re →
        (W.baseChange L).LSeries z =
          Q z * (W.LSeries z * (shortWeierstrassCurve (e^2*A) (e^3*B)).LSeries z) := by
  letI := incAlg hKL
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  letI : Algebra.IsQuadraticExtension K L := ⟨d⟩
  letI : IsGalois K L := inferInstance
  obtain ⟨u,A₀,B₀,hA₀,hB₀⟩ := exists_integral_short_scale A B
  obtain ⟨c,e₀,s₀,he₀,heq,hsq,hs₀⟩ := exists_integral_quadratic_scale e s he hs
  let D : VariableChange K := ⟨u⁻¹,0,0,0⟩
  let D' := D*C
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  let Dtw : VariableChange K := ⟨(c*u)⁻¹,0,0,0⟩
  let I := shortWeierstrassCurve A₀ B₀
  let J := shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)
  have hWI : D' • W = I.baseChange K := by
    change ((⟨u⁻¹,0,0,0⟩ : VariableChange K)*C) • W = I.baseChange K
    rw [mul_smul,hm,short_scale_change,← hA₀,← hB₀]
    exact (shortWeierstrassCurve_map_ringHom (algebraMap (𝓞 K) K) A₀ B₀).symm
  have hTJ : Dtw • T = J.baseChange K := by
    change (⟨(c*u)⁻¹,0,0,0⟩ : VariableChange K) • shortWeierstrassCurve (e^2*A) (e^3*B) = J.baseChange K
    rw [short_scale_change,show J.baseChange K = J.map (algebraMap (𝓞 K) K) from rfl]
    rw [shortWeierstrassCurve_map_ringHom]
    ext <;> simp [J,shortWeierstrassCurve,hA₀,hB₀,heq] <;> ring
  haveI : (shortWeierstrassCurve A B).IsElliptic :=
    hm ▸ (inferInstance : (C • W).IsElliptic)
  letI : T.IsElliptic := short_twist_elliptic A B e he
  have hd : I.Δ ≠ 0 := by
    intro h
    apply (D' • W).isUnit_Δ.ne_zero
    rw [hWI]
    change (I.map (algebraMap (𝓞 K) K)).Δ = 0
    rw [WeierstrassCurve.map_Δ,h,map_zero]
  have hsg₀ : g • s₀ = -s₀ := by
    apply RingOfIntegers.coe_injective
    change g (s₀:L) = -(s₀:L)
    rw [hsq,map_mul,g.commutes,hsg,mul_neg]
  let S := quadraticBadPlaces A₀ B₀ e₀ he₀ hd
  let Q : ℂ → ℂ := badFiberProduct (L := L) (I.baseChange K) S /
    badBaseProduct (I.baseChange K) (J.baseChange K) S
  have hQ₁ := badFiberProduct_unit (L:=L) (I.baseChange K) S
  have hQ₂ := badBaseProduct_unit (I.baseChange K) (J.baseChange K) S
  have hLSW : (I.baseChange K).LSeries = W.LSeries := by
    rw [← hWI,LSeries_variableChange W D']
  have hLST : (J.baseChange K).LSeries = T.LSeries := by
    rw [← hTJ,LSeries_variableChange T Dtw]
  have hbc := model_baseChange D' hWI (L:=L)
  have hLSL : ((I.baseChange K).baseChange L).LSeries = (W.baseChange L).LSeries := by
    rw [← hbc,LSeries_variableChange (W.baseChange L) (D'.baseChange L)]
  refine ⟨Q,hQ₁.1.div hQ₂.1,?_,?_⟩
  · intro z hz
    exact ⟨(hQ₁.2 z hz).1.div (hQ₂.2 z hz).1 (hQ₂.2 z hz).2,
      div_ne_zero (hQ₁.2 z hz).2 (hQ₂.2 z hz).2⟩
  · intro z hz
    have hfac := quadratic_corrected_hasseWeil_product d g A₀ B₀ e₀ s₀ he₀ hd hs₀ hsg₀ z hz
    change ((I.baseChange K).baseChange L).LSeries z *
      badBaseProduct (I.baseChange K) (J.baseChange K) S z =
      ((I.baseChange K).LSeries z * (J.baseChange K).LSeries z) *
        badFiberProduct (L := L) (I.baseChange K) S z at hfac
    rw [hLSL,hLSW,hLST] at hfac
    change (W.baseChange L).LSeries z =
      (badFiberProduct (L := L) (I.baseChange K) S z /
        badBaseProduct (I.baseChange K) (J.baseChange K) S z) * (W.LSeries z * T.LSeries z)
    field_simp [(hQ₂.2 z (by linarith)).2]
    linear_combination hfac

/-- The central-order sum for the actual Hasse–Weil L-series of any
quadratic base change, with no independent factorization assumption. -/
theorem actual_quadratic_central_order_continuation
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : letI := incAlg hKL; s^2 = algebraMap K L e) (hsg : g s = -s)
    {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasMeromorphicHasseWeilL W L₁)
    (h₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂) :
    letI := incAlg hKL
    ∃ M, HasMeromorphicHasseWeilL (W.baseChange L) M ∧
      meromorphicOrderAt M 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  letI := incAlg hKL
  obtain ⟨Q,hQm,hQa,hQ⟩ := actual_quadratic_euler_correction hKL d g W C A B e hm he s hs hsg
  refine ⟨Q*(L₁*L₂),⟨hQm.mul (h₁.1.mul h₂.1),
    (hQa 1 (by norm_num)).1.mul (h₁.2.1.mul h₂.2.1),?_⟩,?_⟩
  · intro z hz
    change Q z * (L₁ z * L₂ z) = (W.baseChange L).LSeries z
    rw [h₁.2.2 z hz,h₂.2.2 z hz]
    exact (hQ z hz).symm
  · rw [meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2,
      meromorphicOrderAt_mul (h₁.1 1) (h₂.1 1)]

/-- The usual quadratic central-order identity for any three specified
continuations holomorphic at one. The identity is independent of the
representatives of the continuations. -/
theorem actual_quadratic_central_order_eq
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : letI := incAlg hKL; s^2 = algebraMap K L e) (hsg : g s = -s)
    {L₀ L₁ L₂ : ℂ → ℂ}
    (h₀ : letI := incAlg hKL; HasMeromorphicHasseWeilL (W.baseChange L) L₀)
    (h₁ : HasMeromorphicHasseWeilL W L₁)
    (h₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂) :
    meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  letI := incAlg hKL
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation hKL d g W C A B e hm he s hs hsg h₁ h₂
  exact (continuation_meromorphicOrderAt_one_eq h₀ hM).trans hord

/-- A meromorphic quotient of the actual Euler products gives the missing
factor when the central-order difference is nonnegative. The quotient
is normalized at removable singularities, and agrees with the genuine
L-series on its convergence half-plane. -/
private theorem continuation_of_corrected_quotient
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    (W₀ : WeierstrassCurve L) (W₁ W₂ : WeierstrassCurve K)
    (Q : ℂ → ℂ) (hQm : Meromorphic Q)
    (hQa : ∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0)
    (hQ : ∀ z : ℂ, (3:ℝ)/2 < z.re →
      W₀.LSeries z = Q z * (W₁.LSeries z * W₂.LSeries z))
    {L₀ L₁ : ℂ → ℂ}
    (h₀ : HasMeromorphicHasseWeilL W₀ L₀)
    (h₁ : HasMeromorphicHasseWeilL W₁ L₁)
    (n : ℕ) (ho : meromorphicOrderAt L₀ 1 =
      meromorphicOrderAt L₁ 1 + ((n:ℤ):WithTop ℤ)) :
    ∃ L₂, HasMeromorphicHasseWeilL W₂ L₂ ∧
      meromorphicOrderAt L₂ 1 = ((n:ℤ):WithTop ℤ) := by
  let f : ℂ → ℂ := L₀/(Q*L₁)
  have hf : Meromorphic f := h₀.1.div (hQm.mul h₁.1)
  have hfo : meromorphicOrderAt f 1 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (L₀/(Q*L₁)) 1 = _
    rw [meromorphicOrderAt_div (h₀.1 1) ((hQm.mul h₁.1) 1),
      meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2,ho]
    lift meromorphicOrderAt L₁ 1 to ℤ using continuation_meromorphicOrderAt_ne_top h₁ 1 with a ha
    rw [← WithTop.coe_add,← WithTop.coe_sub,WithTop.coe_eq_coe]
    ring
  let L₂ := toMeromorphicNFOn f Set.univ
  have hNF (z : ℂ) : MeromorphicNFAt L₂ z :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ z)
  have hLo : meromorphicOrderAt L₂ 1 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (toMeromorphicNFOn f Set.univ) 1 = _
    rw [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (Set.mem_univ 1),hfo]
  refine ⟨L₂,⟨fun z => (hNF z).meromorphicAt,
    (hNF 1).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hLo]; simp),?_⟩,hLo⟩
  intro z hz
  have hQz := hQa z (by linarith)
  have hLz : L₁ z ≠ 0 := by
    rw [h₁.2.2 z hz]
    exact weierstrassLSeries_ne_zero W₁ hz
  have hfa : AnalyticAt ℂ f z :=
    (continuation_analyticAt_of_re_gt h₀ hz).div
      (hQz.1.mul (continuation_analyticAt_of_re_gt h₁ hz)) (mul_ne_zero hQz.2 hLz)
  change toMeromorphicNFOn f Set.univ z = W₂.LSeries z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (Set.mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hfa.meromorphicNFAt]
  change L₀ z / (Q z * L₁ z) = W₂.LSeries z
  rw [h₀.2.2 z hz,hQ z hz]
  exact (div_eq_iff (mul_ne_zero hQz.2 hLz)).mpr (by rw [h₁.2.2 z hz]; ring)

/-- Weak BSD and finite Sha synthesize from the curve and its genuine
quadratic twist in every rank, without an assumed L-series identity. -/
theorem weakBSDAndFiniteSha_quadratic_synthesis
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hW : WeakBSDAndFiniteSha K W)
    (hT : WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    letI := incAlg hKL
    WeakBSDAndFiniteSha L (W.baseChange L) := by
  letI := incAlg hKL
  have hfin := (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mpr
    ⟨hW.1,hT.1⟩
  obtain ⟨L₁,h₁,ho₁⟩ := hW.2
  obtain ⟨L₂,h₂,ho₂⟩ := hT.2
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation hKL d g W C A B e hm he s hs hsg h₁ h₂
  refine ⟨hfin,M,hM,?_⟩
  rw [hord,ho₁,ho₂,finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs,
    Nat.cast_add,WithTop.coe_add]

/-- Genuine two-out-of-three cancellation in every rank. The missing
factor's continuation is constructed, rather than assumed, by
the normalized meromorphic quotient and the known rank difference. -/
theorem weakBSDAndFiniteSha_quadratic_cancel
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hOne : WeakBSDAndFiniteSha K W ∨
      WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    WeakBSDAndFiniteSha K W ∧
      WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  letI := incAlg hKL
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  obtain ⟨hfin₁,hfin₂⟩ :=
    (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mp hWL.1
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  obtain ⟨L₀,h₀,ho₀⟩ := hWL.2
  obtain ⟨Q,hQm,hQa,hQ⟩ := actual_quadratic_euler_correction hKL d g W C A B e hm he s hs hsg
  rcases hOne with hW | hT
  · obtain ⟨L₁,h₁,ho₁⟩ := hW.2
    have ho : meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₁ 1 +
        ((Module.finrank ℤ T.toAffine.Point : ℤ) : WithTop ℤ) := by
      rw [ho₀,ho₁,hrks,Nat.cast_add,WithTop.coe_add]
    obtain ⟨L₂,h₂,ho₂⟩ := continuation_of_corrected_quotient (W.baseChange L) W T Q
      hQm hQa hQ h₀ h₁ (Module.finrank ℤ T.toAffine.Point) ho
    exact ⟨hW,⟨hfin₂,L₂,h₂,ho₂⟩⟩
  · obtain ⟨L₂,h₂,ho₂⟩ := hT.2
    have ho : meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₂ 1 +
        ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) := by
      rw [ho₀,ho₂,hrks,Nat.cast_add,WithTop.coe_add,add_comm]
    have hQ' (z : ℂ) (hz : (3:ℝ)/2 < z.re) :
        (W.baseChange L).LSeries z = Q z * (T.LSeries z * W.LSeries z) := by
      rw [hQ z hz,mul_comm (W.LSeries z) (T.LSeries z)]
    obtain ⟨L₁,h₁,ho₁⟩ := continuation_of_corrected_quotient (W.baseChange L) T W Q
      hQm hQa hQ' h₀ h₂ (Module.finrank ℤ W.toAffine.Point) ho
    exact ⟨⟨hfin₁,L₁,h₁,ho₁⟩,hT⟩

/-- Rank-zero descent when both factor L-series have continuations
holomorphic at the central point. The nonnegative orders sum to zero. -/
theorem weakBSDAndFiniteSha_quadratic_rankZero_descent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂)
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hrank0 : letI := incAlg hKL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    WeakBSDAndFiniteSha K W ∧
      WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  letI := incAlg hKL
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  obtain ⟨hfin₁,hfin₂⟩ :=
    (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mp hWL.1
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  have hrk₁ : Module.finrank ℤ W.toAffine.Point = 0 := by omega
  have hrk₂ : Module.finrank ℤ T.toAffine.Point = 0 := by dsimp [T]; omega
  obtain ⟨LB,hLB,hoB⟩ := hWL.2
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation hKL d g W C A B e hm he s hs hsg hL₁ hL₂
  have hsum : meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 = 0 := by
    rw [← hord,continuation_meromorphicOrderAt_one_eq hM hLB,hoB,hrank0]
    rfl
  have hnn₁ : (0 : WithTop ℤ) ≤ meromorphicOrderAt L₁ 1 :=
    hL₁.2.1.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hL₁.2.1
  have hnn₂ : (0 : WithTop ℤ) ≤ meromorphicOrderAt L₂ 1 :=
    hL₂.2.1.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hL₂.2.1
  lift meromorphicOrderAt L₁ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₁ 1 with a₁ ha₁_eq
  lift meromorphicOrderAt L₂ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₂ 1 with a₂ ha₂_eq
  have ha₁_nn : 0 ≤ a₁ := WithTop.coe_le_coe.mp hnn₁
  have ha₂_nn : 0 ≤ a₂ := WithTop.coe_le_coe.mp hnn₂
  have hsum0 : a₁ + a₂ = 0 := by
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hsum
    exact hsum
  have ha₁0 : a₁ = 0 := by omega
  have ha₂0 : a₂ = 0 := by omega
  refine ⟨⟨hfin₁,L₁,hL₁,?_⟩,⟨hfin₂,L₂,hL₂,?_⟩⟩
  · rw [← ha₁_eq,ha₁0,hrk₁]; rfl
  · rw [← ha₂_eq,ha₂0,hrk₂]; rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
