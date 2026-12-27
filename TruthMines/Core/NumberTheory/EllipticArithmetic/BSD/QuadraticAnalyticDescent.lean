module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticCorrectedContinuation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.QuadraticIntegralPresentation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.WeakPredicates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.AnalyticGerm
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.ShaBaseChange

/-! # Actual WeakBSD synthesis and rank-zero descent with no assumed L-factorization -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open NumberField WeierstrassCurve IntermediateField Module
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- Pull the actual corrected continuation across an arbitrary
Weierstrass coordinate change from an integral short model. -/
theorem actual_quadratic_central_order_continuation
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : 𝓞 K)
    (hm : C • W = shortWeierstrassCurve (A:K) (B:K)) (he : e ≠ 0)
    (s : 𝓞 L)
    (hs : letI := incAlg hKL; s^2 = algebraMap (𝓞 K) (𝓞 L) e)
    (hsg : letI := incAlg hKL; g • s = -s)
    {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasMeromorphicHasseWeilL W L₁)
    (h₂ : HasMeromorphicHasseWeilL
      (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) L₂) :
    letI := incAlg hKL
    ∃ M, HasMeromorphicHasseWeilL (W.baseChange L) M ∧
      meromorphicOrderAt M 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  letI := incAlg hKL
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  letI : Algebra.IsQuadraticExtension K L := ⟨d⟩
  letI : IsGalois K L := inferInstance
  let I := shortWeierstrassCurve A B
  let J := shortWeierstrassCurve (e^2*A) (e^3*B)
  have hm' : C • W = I.baseChange K := by
    rw [hm]
    exact (shortWeierstrassCurve_map_ringHom (algebraMap (𝓞 K) K) A B).symm
  have ht : J.baseChange K = shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K)) := by
    change J.map (algebraMap (𝓞 K) K) = _
    rw [shortWeierstrassCurve_map_ringHom]
    simp [J]
  have hd : I.Δ ≠ 0 := by
    intro h
    apply (C • W).isUnit_Δ.ne_zero
    rw [hm']
    change (I.map (algebraMap (𝓞 K) K)).Δ = 0
    rw [WeierstrassCurve.map_Δ,h,map_zero]
  have hs0 : s ≠ 0 := by
    intro h
    apply he
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
    rw [← hs,h,zero_pow (by decide),map_zero]
  have hg : g ≠ 1 := by
    intro h
    rw [h,one_smul] at hsg
    exact hs0 (self_eq_neg.mp hsg)
  have h₁' : HasMeromorphicHasseWeilL (I.baseChange K) L₁ := by
    rw [← hm']
    exact (hasMeromorphicHasseWeilL_variableChange_iff W C L₁).mpr h₁
  have h₂' : HasMeromorphicHasseWeilL (J.baseChange K) L₂ := by rw [ht]; exact h₂
  obtain ⟨M,hM,hord⟩ := quadratic_corrected_continuation d g hg A B e s he hd hs hsg h₁' h₂'
  have hmL : C.baseChange L • W.baseChange L = (I.baseChange K).baseChange L :=
    model_baseChange C hm'
  refine ⟨M, (hasMeromorphicHasseWeilL_variableChange_iff (W.baseChange L) (C.baseChange L) M).mp ?_,hord⟩
  rw [hmL]
  exact hM

/-- Weak BSD and finiteness of Sha synthesize over the actual quadratic
base change from the curve and its twist, with the L-factorization now
proved from genuine Euler products rather than assumed. -/
theorem weakBSDAndFiniteSha_quadratic_integral_synthesis
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : 𝓞 K)
    (hm : C • W = shortWeierstrassCurve (A:K) (B:K)) (he : e ≠ 0)
    (s : 𝓞 L)
    (hs : letI := incAlg hKL; s^2 = algebraMap (𝓞 K) (𝓞 L) e)
    (hsg : letI := incAlg hKL; g • s = -s)
    [(shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))).IsElliptic]
    (hW : WeakBSDAndFiniteSha K W)
    (hT : WeakBSDAndFiniteSha K (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K)))) :
    letI := incAlg hKL
    WeakBSDAndFiniteSha L (W.baseChange L) := by
  letI := incAlg hKL
  have he' : (e:K) ≠ 0 := fun h => he (RingOfIntegers.coe_injective (by simpa using h))
  have hs' : (s:L)^2 = algebraMap K L (e:K) := congrArg Subtype.val hs
  have hsg' : g (s:L) = -(s:L) := congrArg Subtype.val hsg
  have hs0 : (s:L) ≠ 0 := by
    intro h
    apply he'
    apply (FaithfulSMul.algebraMap_injective K L)
    rw [← hs',h,zero_pow (by decide),map_zero]
  have hfin := (finite_pointSha_quadraticBaseChange_iff hKL d g W C
    (A:K) (B:K) (e:K) hm he' (s:L) hs0 hsg' hs').mpr ⟨hW.1,hT.1⟩
  obtain ⟨L₁,h₁,ho₁⟩ := hW.2
  obtain ⟨L₂,h₂,ho₂⟩ := hT.2
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation hKL d g W C A B e hm he s hs hsg h₁ h₂
  refine ⟨hfin,M,hM,?_⟩
  rw [hord,ho₁,ho₂,finrank_quadratic_baseChange d g W C (A:K) (B:K) (e:K) hm he' (s:L) hs0 hsg' hs',
    Nat.cast_add,WithTop.coe_add]

/-- Rank-zero WeakBSD and finite Sha descend to both genuine factors of an
integral quadratic presentation. The analytic factorization hypothesis
has been eliminated by the proved finite-unit corrected Euler identity. -/
theorem weakBSDAndFiniteSha_quadratic_integral_rankZero_descent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : 𝓞 K)
    (hm : C • W = shortWeierstrassCurve (A:K) (B:K)) (he : e ≠ 0)
    (s : 𝓞 L)
    (hs : letI := incAlg hKL; s^2 = algebraMap (𝓞 K) (𝓞 L) e)
    (hsg : letI := incAlg hKL; g • s = -s)
    [(shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))).IsElliptic]
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL
      (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) L₂)
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hrank0 : letI := incAlg hKL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    WeakBSDAndFiniteSha K W ∧
      WeakBSDAndFiniteSha K (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) := by
  letI := incAlg hKL
  let T := shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))
  have he' : (e:K) ≠ 0 := fun h => he (RingOfIntegers.coe_injective (by simpa using h))
  have hs' : (s:L)^2 = algebraMap K L (e:K) := congrArg Subtype.val hs
  have hsg' : g (s:L) = -(s:L) := congrArg Subtype.val hsg
  have hs0 : (s:L) ≠ 0 := by
    intro h
    apply he'
    apply (FaithfulSMul.algebraMap_injective K L)
    rw [← hs',h,zero_pow (by decide),map_zero]
  obtain ⟨hfin₁,hfin₂⟩ := (finite_pointSha_quadraticBaseChange_iff hKL d g W C
    (A:K) (B:K) (e:K) hm he' (s:L) hs0 hsg' hs').mp hWL.1
  have hrks := finrank_quadratic_baseChange d g W C (A:K) (B:K) (e:K) hm he'
    (s:L) hs0 hsg' hs'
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


/-- All-rank cancellation: if the base change satisfies WeakBSD and
finite Sha, and one of its two factors does too, so does the other
factor as soon as its genuine L-series has a continuation holomorphic
at one. No equality of L-series or formal spectral data are assumed. -/
theorem weakBSDAndFiniteSha_quadratic_integral_cancel
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : 𝓞 K)
    (hm : C • W = shortWeierstrassCurve (A:K) (B:K)) (he : e ≠ 0)
    (s : 𝓞 L)
    (hs : letI := incAlg hKL; s^2 = algebraMap (𝓞 K) (𝓞 L) e)
    (hsg : letI := incAlg hKL; g • s = -s)
    [(shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))).IsElliptic]
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL
      (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) L₂)
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hOne : WeakBSDAndFiniteSha K W ∨
      WeakBSDAndFiniteSha K (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K)))) :
    WeakBSDAndFiniteSha K W ∧
      WeakBSDAndFiniteSha K (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) := by
  letI := incAlg hKL
  let T := shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))
  have he' : (e:K) ≠ 0 := fun h => he (RingOfIntegers.coe_injective (by simpa using h))
  have hs' : (s:L)^2 = algebraMap K L (e:K) := congrArg Subtype.val hs
  have hsg' : g (s:L) = -(s:L) := congrArg Subtype.val hsg
  have hs0 : (s:L) ≠ 0 := by
    intro h
    apply he'
    apply (FaithfulSMul.algebraMap_injective K L)
    rw [← hs',h,zero_pow (by decide),map_zero]
  obtain ⟨hfin₁,hfin₂⟩ := (finite_pointSha_quadraticBaseChange_iff hKL d g W C
    (A:K) (B:K) (e:K) hm he' (s:L) hs0 hsg' hs').mp hWL.1
  have hrks := finrank_quadratic_baseChange d g W C (A:K) (B:K) (e:K) hm he'
    (s:L) hs0 hsg' hs'
  obtain ⟨LB,hLB,hoB⟩ := hWL.2
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation hKL d g W C A B e hm he s hs hsg hL₁ hL₂
  have hsum : meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 =
      ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) +
        ((Module.finrank ℤ T.toAffine.Point : ℤ) : WithTop ℤ) := by
    rw [← hord,continuation_meromorphicOrderAt_one_eq hM hLB,hoB,hrks,Nat.cast_add,WithTop.coe_add]
  have hKnown : (meromorphicOrderAt L₁ 1 =
      ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ)) ∨
      (meromorphicOrderAt L₂ 1 =
        ((Module.finrank ℤ T.toAffine.Point : ℤ) : WithTop ℤ)) := by
    rcases hOne with hw | ht
    · obtain ⟨F,hF,ho⟩ := hw.2
      exact Or.inl ((continuation_meromorphicOrderAt_one_eq hL₁ hF).trans ho)
    · obtain ⟨F,hF,ho⟩ := ht.2
      exact Or.inr ((continuation_meromorphicOrderAt_one_eq hL₂ hF).trans ho)
  lift meromorphicOrderAt L₁ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₁ 1 with a₁ ha₁_eq
  lift meromorphicOrderAt L₂ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₂ 1 with a₂ ha₂_eq
  have hsumZ : a₁ + a₂ =
      (Module.finrank ℤ W.toAffine.Point : ℤ) +
        (Module.finrank ℤ T.toAffine.Point : ℤ) := by
    rw [← WithTop.coe_add,← WithTop.coe_add,WithTop.coe_eq_coe] at hsum
    exact hsum
  have h₁Z : a₁ = (Module.finrank ℤ W.toAffine.Point : ℤ) := by
    rcases hKnown with h | h
    · exact WithTop.coe_eq_coe.mp h
    · have := WithTop.coe_eq_coe.mp h; omega
  have h₂Z : a₂ = (Module.finrank ℤ T.toAffine.Point : ℤ) := by omega
  refine ⟨⟨hfin₁,L₁,hL₁,?_⟩,⟨hfin₂,L₂,hL₂,?_⟩⟩
  · rw [← ha₁_eq,h₁Z]
  · rw [← ha₂_eq,h₂Z]

/-- Every quadratic extension and every elliptic curve admit an integral
presentation for which the genuine WeakBSD synthesis and rank-zero
descent theorems apply. The second curve is the actual quadratic twist. -/
theorem exists_quadratic_integral_weakBSD_descent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    letI := incAlg hKL
    ∃ (C : VariableChange K) (A B e : 𝓞 K) (g : L ≃ₐ[K] L) (s : 𝓞 L),
      C • W = shortWeierstrassCurve (A:K) (B:K) ∧ e ≠ 0 ∧
      s^2 = algebraMap (𝓞 K) (𝓞 L) e ∧ g • s = -s ∧
      ∃ (_ : (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))).IsElliptic),
        ((WeakBSDAndFiniteSha K W ∧ WeakBSDAndFiniteSha K
          (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K)))) →
            WeakBSDAndFiniteSha L (W.baseChange L)) ∧
        (∀ {L₁ L₂ : ℂ → ℂ},
          HasMeromorphicHasseWeilL W L₁ →
          HasMeromorphicHasseWeilL (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K))) L₂ →
          WeakBSDAndFiniteSha L (W.baseChange L) →
          Module.finrank ℤ (W.baseChange L).toAffine.Point = 0 →
          WeakBSDAndFiniteSha K W ∧ WeakBSDAndFiniteSha K
            (shortWeierstrassCurve ((e:K)^2*(A:K)) ((e:K)^3*(B:K)))) := by
  letI := incAlg hKL
  obtain ⟨C,A,B,hm⟩ := exists_integral_short_model W
  obtain ⟨g,_,e,s,he,hs,hsg⟩ := exists_integral_quadratic_generator (K := K) (L := L) d
  haveI : (shortWeierstrassCurve (A:K) (B:K)).IsElliptic :=
    hm ▸ (inferInstance : (C • W).IsElliptic)
  have he' : (e:K) ≠ 0 := fun h => he (RingOfIntegers.coe_injective (by simpa using h))
  haveI := short_twist_elliptic (A:K) (B:K) (e:K) he'
  refine ⟨C,A,B,e,g,s,hm,he,hs,hsg,inferInstance,?_,?_⟩
  · rintro ⟨hW,hT⟩
    exact weakBSDAndFiniteSha_quadratic_integral_synthesis hKL d g W C A B e hm he s hs hsg hW hT
  · intro L₁ L₂ h₁ h₂ hWL hrank
    exact weakBSDAndFiniteSha_quadratic_integral_rankZero_descent hKL d g W C A B e hm he s hs hsg h₁ h₂ hWL hrank

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
