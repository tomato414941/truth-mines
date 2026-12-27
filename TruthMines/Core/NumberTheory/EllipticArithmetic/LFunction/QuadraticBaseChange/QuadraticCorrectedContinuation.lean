module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticGoodPrimeEuler
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Analysis.Meromorphic.Order

/-! # Actual quadratic Euler descent with finite central-unit corrections -/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The finite set of primes dividing a nonzero integral element. -/
def finitePlaceDivisors (a : 𝓞 K) (ha : a ≠ 0) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (I := Ideal.span {a}) (by simpa [Ideal.span_singleton_eq_bot] using ha)).toFinset

theorem mem_finitePlaceDivisors_iff (a : 𝓞 K) (ha : a ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ finitePlaceDivisors a ha ↔ a ∈ v.asIdeal := by
  change v ∈ (Ideal.finite_factors (I:=Ideal.span {a}) (by simpa [Ideal.span_singleton_eq_bot] using ha)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset,Set.mem_setOf_eq,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

/-- The actual exceptional finite-place set for an integral short
equation and a quadratic radicand. -/
def quadraticBadPlaces (A B e : 𝓞 K) (he : e ≠ 0)
    (hΔ : (shortWeierstrassCurve A B).Δ ≠ 0) : Finset (HeightOneSpectrum (𝓞 K)) :=
  finitePlaceDivisors (2*e*(shortWeierstrassCurve A B).Δ)
    (mul_ne_zero (mul_ne_zero (by norm_num) he) hΔ)

/-- An actual quadratic extension gives the global elliptic Euler
factorization on the Hasse half-plane after multiplication by the
finite Euler factors excluded at bad primes. -/
theorem quadratic_corrected_hasseWeil_product
    [IsGalois K L] (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : 𝓞 K) (s : 𝓞 L)
    (he : e ≠ 0) (hΔ : (shortWeierstrassCurve A B).Δ ≠ 0)
    (hs : s^2 = algebraMap (𝓞 K) (𝓞 L) e) (hsg : g • s = -s)
    (z : ℂ) (hz : (3:ℝ)/2 < z.re) :
    let I := shortWeierstrassCurve A B
    let J := shortWeierstrassCurve (e^2*A) (e^3*B)
    let W := I.baseChange K
    let T := J.baseChange K
    let S := quadraticBadPlaces A B e he hΔ
    (W.baseChange L).LSeries z * badBaseProduct W T S z =
      (W.LSeries z * T.LSeries z) * badFiberProduct (L := L) W S z := by
  dsimp only
  apply corrected_globalEuler_product _ _ _ hz
  intro v hv
  have hn : 2*e*(shortWeierstrassCurve A B).Δ ∉ v.asIdeal :=
    fun h => hv ((mem_finitePlaceDivisors_iff _ _ v).mpr h)
  have h2 : (2:𝓞 K) ∉ v.asIdeal := fun h =>
    hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have he' : e ∉ v.asIdeal := fun h =>
    hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have hΔ' : (shortWeierstrassCurve A B).Δ ∉ v.asIdeal :=
    fun h => hn (v.asIdeal.mul_mem_left _ h)
  exact quadratic_goodLocalEuler_product d g hg A B e s hs hsg v h2 he' hΔ' z

theorem badFiberProduct_unit (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (badFiberProduct (L := L) W S) ∧
      ∀ z : ℂ, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (badFiberProduct (L := L) W S) z ∧ badFiberProduct (L := L) W S z ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [badFiberProduct,Finset.prod_empty]
    exact ⟨fun _ => analyticAt_const.meromorphicAt, fun _ _ => ⟨analyticAt_const,one_ne_zero⟩⟩
  | insert v S hv ih =>
    have heq : badFiberProduct (L := L) W (insert v S) =
        localFiberEulerProduct (L := L) W v * badFiberProduct (L := L) W S := by
      funext z
      simp [badFiberProduct,hv]
    rw [heq]
    have h := localFiberEulerProduct_unit (L := L) W v
    exact ⟨h.1.mul ih.1,fun z hz => ⟨((h.2 z hz).1).mul (ih.2 z hz).1,
      mul_ne_zero (h.2 z hz).2 (ih.2 z hz).2⟩⟩

theorem badBaseProduct_unit (W T : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (badBaseProduct W T S) ∧
      ∀ z : ℂ, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (badBaseProduct W T S) z ∧ badBaseProduct W T S z ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [badBaseProduct,Finset.prod_empty]
    exact ⟨fun _ => analyticAt_const.meromorphicAt, fun _ _ => ⟨analyticAt_const,one_ne_zero⟩⟩
  | insert v S hv ih =>
    have heq : badBaseProduct W T (insert v S) =
        ((fun z => numberFieldEulerFactor W z v) * (fun z => numberFieldEulerFactor T z v)) * badBaseProduct W T S := by
      funext z
      simp [badBaseProduct,hv]
    rw [heq]
    have hW := numberFieldEulerFactor_meromorphic_unit W v
    have hT := numberFieldEulerFactor_meromorphic_unit T v
    exact ⟨(hW.1.mul hT.1).mul ih.1,fun z hz =>
      ⟨((hW.2 z hz).1.mul (hT.2 z hz).1).mul (ih.2 z hz).1,
        mul_ne_zero (mul_ne_zero (hW.2 z hz).2 (hT.2 z hz).2) (ih.2 z hz).2⟩⟩

/-- Construct the actual meromorphic continuation of the quadratic base-change
L-series from the two factors, preserving the sum of their central orders.
Unlike the elementary formal product identity, this includes the proved
finite correction factors of the actual arithmetic L-series. -/
theorem quadratic_corrected_continuation
    [IsGalois K L] (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L) (hg : g ≠ 1)
    (A B e : 𝓞 K) (s : 𝓞 L)
    (he : e ≠ 0) (hΔ : (shortWeierstrassCurve A B).Δ ≠ 0)
    (hs : s^2 = algebraMap (𝓞 K) (𝓞 L) e) (hsg : g • s = -s)
    {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasMeromorphicHasseWeilL ((shortWeierstrassCurve A B).baseChange K) L₁)
    (h₂ : HasMeromorphicHasseWeilL ((shortWeierstrassCurve (e^2*A) (e^3*B)).baseChange K) L₂) :
    ∃ M : ℂ → ℂ,
      HasMeromorphicHasseWeilL (((shortWeierstrassCurve A B).baseChange K).baseChange L) M ∧
      meromorphicOrderAt M 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  let W := (shortWeierstrassCurve A B).baseChange K
  let T := (shortWeierstrassCurve (e^2*A) (e^3*B)).baseChange K
  let S := quadraticBadPlaces A B e he hΔ
  let Q : ℂ → ℂ := badFiberProduct (L := L) W S / badBaseProduct W T S
  have hA := badFiberProduct_unit (L := L) W S
  have hB := badBaseProduct_unit W T S
  have hQmero : Meromorphic Q := hA.1.div hB.1
  have hQanal : AnalyticAt ℂ Q 1 :=
    (hA.2 1 (by norm_num)).1.div (hB.2 1 (by norm_num)).1 (hB.2 1 (by norm_num)).2
  have hQne : Q 1 ≠ 0 :=
    div_ne_zero (hA.2 1 (by norm_num)).2 (hB.2 1 (by norm_num)).2
  refine ⟨Q*(L₁*L₂), ⟨hQmero.mul (h₁.1.mul h₂.1), hQanal.mul (h₁.2.1.mul h₂.2.1),?_⟩,?_⟩
  · intro z hz
    have hfac := quadratic_corrected_hasseWeil_product d g hg A B e s he hΔ hs hsg z hz
    change (W.baseChange L).LSeries z * badBaseProduct W T S z =
      (W.LSeries z * T.LSeries z) * badFiberProduct (L := L) W S z at hfac
    have hb := (hB.2 z (by linarith)).2
    change (badFiberProduct (L := L) W S z / badBaseProduct W T S z) * (L₁ z * L₂ z) =
      (W.baseChange L).LSeries z
    rw [h₁.2.2 z hz,h₂.2.2 z hz]
    field_simp [hb]
    linear_combination -hfac
  · rw [meromorphicOrderAt_mul_of_ne_zero hQanal hQne,
      meromorphicOrderAt_mul (h₁.1 1) (h₂.1 1)]

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
