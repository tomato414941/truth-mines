module

public import TruthMines.FunctorialityProbeInjectivity.Defs
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.EuclideanDomain

/-!
# Logarithmic Derivatives of Formally Induced Satake Polynomials & Circle-Reflection Recovery

Proves:
1. Analytic logarithmic-derivative power-series identity on `‖z‖ ≤ q^{-1/2}`:
   `-z P'(z) / P(z) = ∑_{k ≥ 1} B(k) z^k` for finite products `P(X) = ∏_{u ∈ I} (1 - α_u X^{f_u})`
   under Jacquet–Shalika root bounds `‖α_u‖ < q^{f_u / 2}`, and uniqueness of `P ∈ ℂ[X]` from its
   logarithmic derivative and grouped Satake traces.
2. `finite_character_probe_satake_recovery_proof` (**Theorem 3b**): finite `j = 0` symmetric-test
   real-part recovery of `relInducedSatakePoly ι π v` across `ℓ ≥ 4D + 1` root-of-unity Frobenius
   twists over arbitrary number-field extensions `ι : F →+* E`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial Complex BigOperators NumberField Filter Set
open scoped Topology Classical
open TruthMines.Core.NumberTheory.Arith

/-! ## 1. Abstract Satake-type finite Euler factors and logarithmic derivative series -/

section EulerFactorLogDeriv

variable {ι : Type*}

/-- Finite Euler-factor polynomial `∏_{u ∈ s} (1 - α_u X^{f_u})`. -/
def eulerFactorPoly (s : Finset ι) (f : ι → ℕ) (α : ι → ℂ) : ℂ[X] :=
  ∏ u ∈ s, (1 - Polynomial.C (α u) * Polynomial.X ^ (f u))

/-- Grouped power-sum trace `∑_{u ∈ s, f_u ∣ k} f_u α_u^{k / f_u}`. -/
def eulerGroupedTrace (s : Finset ι) (f : ι → ℕ) (α : ι → ℂ) (k : ℕ) : ℂ :=
  ∑ u ∈ s, if f u ∣ k then (f u : ℂ) * (α u) ^ (k / f u) else 0

lemma eulerFactorPoly_eval_zero (s : Finset ι) (f : ι → ℕ) (α : ι → ℂ)
    (hf : ∀ u ∈ s, 1 ≤ f u) :
    (eulerFactorPoly s f α).eval 0 = 1 := by
  unfold eulerFactorPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun u hu => ?_
  have hfu : f u ≠ 0 := by have := hf u hu; omega
  simp [zero_pow hfu]

lemma sqrt_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ n : ℕ, Real.sqrt (a ^ n) = (Real.sqrt a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), sqrt_pow_of_nonneg ha n, pow_succ]

lemma norm_term_lt_one_of_le {q : ℝ} (hq : 1 < q) {f : ℕ} (_hf : 1 ≤ f) {α z : ℂ}
    (hα : ‖α‖ < (Real.sqrt q) ^ f) (hz : ‖z‖ ≤ (Real.sqrt q)⁻¹) :
    ‖α * z ^ f‖ < 1 := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  rw [norm_mul, norm_pow]
  have hz_pow : ‖z‖ ^ f ≤ ((Real.sqrt q)⁻¹) ^ f :=
    pow_le_pow_left₀ (norm_nonneg z) hz f
  calc
    ‖α‖ * ‖z‖ ^ f
        ≤ ‖α‖ * ((Real.sqrt q)⁻¹) ^ f :=
          mul_le_mul_of_nonneg_left hz_pow (norm_nonneg α)
    _ < (Real.sqrt q) ^ f * ((Real.sqrt q)⁻¹) ^ f :=
          mul_lt_mul_of_pos_right hα (pow_pos (inv_pos.mpr hsq_pos) f)
    _ = (Real.sqrt q * (Real.sqrt q)⁻¹) ^ f := (mul_pow _ _ _).symm
    _ = 1 := by rw [mul_inv_cancel₀ hsq_pos.ne', one_pow]

lemma eulerFactorPoly_eval_ne_zero (s : Finset ι) (f : ι → ℕ) (α : ι → ℂ) {q : ℝ}
    (hq : 1 < q) (hf : ∀ u ∈ s, 1 ≤ f u)
    (hα : ∀ u ∈ s, ‖α u‖ < (Real.sqrt q) ^ (f u))
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt q)⁻¹) :
    (eulerFactorPoly s f α).eval z ≠ 0 := by
  unfold eulerFactorPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro u hu
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  intro hsub
  have heq : α u * z ^ f u = 1 := (sub_eq_zero.mp hsub).symm
  have hlt := norm_term_lt_one_of_le hq (hf u hu) (hα u hu) hz
  rw [heq, norm_one] at hlt
  exact lt_irrefl _ hlt

lemma deriv_prod_div_eval [DecidableEq ι] (s : Finset ι) (g : ι → ℂ[X]) (z : ℂ)
    (hne : ∀ u ∈ s, (g u).eval z ≠ 0) :
    (∏ u ∈ s, g u).derivative.eval z / (∏ u ∈ s, g u).eval z =
      ∑ u ∈ s, (g u).derivative.eval z / (g u).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : (g a).eval z ≠ 0 := hne a (Finset.mem_insert_self a t)
    have ht_all : ∀ u ∈ t, (g u).eval z ≠ 0 :=
      fun u hu => hne u (Finset.mem_insert_of_mem hu)
    have ht : (∏ u ∈ t, g u).eval z ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      exact ht_all
    rw [Finset.prod_insert hat, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Finset.sum_insert hat,
      ← ih ht_all]
    field_simp [ha, ht]

/-- Logarithmic derivative of a single factor `1 - α X^d` for `‖α z^d‖ < 1`. -/
lemma single_factor_hasSum {d : ℕ} (hd : 1 ≤ d) {α z : ℂ} (hnorm : ‖α * z ^ d‖ < 1) :
    HasSum (fun k : ℕ => if 1 ≤ k then (if d ∣ k then (d : ℂ) * α ^ (k / d) else 0) * z ^ k else 0)
      ((d : ℂ) * (α * z ^ d) / (1 - α * z ^ d)) := by
  have hd_pos : 0 < d := by omega
  have hgeom : HasSum (fun m : ℕ => (d : ℂ) * (α * z ^ d) * (α * z ^ d) ^ m)
      ((d : ℂ) * (α * z ^ d) * (1 - α * z ^ d)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hnorm).mul_left ((d : ℂ) * (α * z ^ d))
  rw [← div_eq_mul_inv] at hgeom
  let emb : ℕ → ℕ := fun m => (m + 1) * d
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ h
    have := Nat.mul_right_cancel hd_pos h
    omega
  have hcomp : HasSum
      ((fun k : ℕ => if 1 ≤ k then (if d ∣ k then (d : ℂ) * α ^ (k / d) else 0) * z ^ k else 0) ∘
        emb)
      ((d : ℂ) * (α * z ^ d) / (1 - α * z ^ d)) := by
    refine hgeom.congr_fun fun m => ?_
    dsimp [emb]
    have hm1 : 1 ≤ (m + 1) * d := Nat.mul_pos (Nat.succ_pos m) hd_pos
    have hdiv : d ∣ (m + 1) * d := ⟨m + 1, by ring⟩
    rw [ite_eq_left hm1, ite_eq_left hdiv, Nat.mul_div_cancel _ hd_pos]
    calc
      (d : ℂ) * α ^ (m + 1) * z ^ ((m + 1) * d)
          = (d : ℂ) * α ^ (m + 1) * (z ^ d) ^ (m + 1) := by
            rw [mul_comm (m + 1) d, pow_mul]
      _ = (d : ℂ) * (α * z ^ d) ^ (m + 1) := by rw [mul_pow]; ring
      _ = (d : ℂ) * (α * z ^ d) * (α * z ^ d) ^ m := by rw [pow_succ']; ring
  refine (Function.Injective.hasSum_iff hemb_inj ?_).mp hcomp
  intro k hk
  by_cases hk1 : 1 ≤ k
  · rw [ite_eq_left hk1]
    by_cases hdk : d ∣ k
    · exfalso
      obtain ⟨r, rfl⟩ := hdk
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        simp at hk1
      refine hk ⟨r - 1, ?_⟩
      dsimp [emb]
      rw [Nat.sub_add_cancel hr1, mul_comm]
    · simp [hdk]
  · simp [hk1]

/-- Analytic logarithmic derivative of `eulerFactorPoly s f α` on `‖z‖ ≤ q^{-1/2}`. -/
lemma eulerFactorPoly_logDeriv_hasSum (s : Finset ι) (f : ι → ℕ) (α : ι → ℂ) {q : ℝ}
    (hq : 1 < q) (hf : ∀ u ∈ s, 1 ≤ f u)
    (hα : ∀ u ∈ s, ‖α u‖ < (Real.sqrt q) ^ (f u))
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt q)⁻¹) :
    HasSum (fun k : ℕ => if 1 ≤ k then eulerGroupedTrace s f α k * z ^ k else 0)
      (-z * (eulerFactorPoly s f α).derivative.eval z / (eulerFactorPoly s f α).eval z) := by
  classical
  have hsum := hasSum_sum (s := s) (f := fun u k =>
    if 1 ≤ k then (if f u ∣ k then (f u : ℂ) * (α u) ^ (k / f u) else 0) * z ^ k else 0)
    (fun u hu => single_factor_hasSum (hf u hu) (norm_term_lt_one_of_le hq (hf u hu) (hα u hu) hz))
  have hterm : (fun k : ℕ => ∑ u ∈ s,
      (if 1 ≤ k then (if f u ∣ k then (f u : ℂ) * (α u) ^ (k / f u) else 0) * z ^ k else 0)) =
      (fun k : ℕ => if 1 ≤ k then eulerGroupedTrace s f α k * z ^ k else 0) := by
    funext k
    by_cases hk : 1 ≤ k
    · simp [hk, eulerGroupedTrace, Finset.sum_mul]
    · simp [hk]
  rw [hterm] at hsum
  have hval : (∑ u ∈ s, (f u : ℂ) * (α u * z ^ f u) / (1 - α u * z ^ f u)) =
      -z * (eulerFactorPoly s f α).derivative.eval z / (eulerFactorPoly s f α).eval z := by
    unfold eulerFactorPoly
    have hfac_ne : ∀ u ∈ s, (1 - Polynomial.C (α u) * Polynomial.X ^ f u).eval z ≠ 0 := by
      intro u hu
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
      intro h0
      have hlt := norm_term_lt_one_of_le hq (hf u hu) (hα u hu) hz
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
      exact lt_irrefl _ hlt
    rw [mul_div_assoc (-z), deriv_prod_div_eval s _ z hfac_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hfu : 1 ≤ f u := hf u hu
    have hderiv : (1 - Polynomial.C (α u) * Polynomial.X ^ f u).derivative.eval z =
        -(α u * (f u : ℂ) * z ^ (f u - 1)) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
      ring
    have heval : (1 - Polynomial.C (α u) * Polynomial.X ^ f u).eval z = 1 - α u * z ^ f u := by
      simp
    rw [hderiv, heval]
    have hzpow : z * z ^ (f u - 1) = z ^ f u := by
      rw [← pow_succ', Nat.sub_add_cancel hfu]
    calc
      (f u : ℂ) * (α u * z ^ f u) / (1 - α u * z ^ f u)
          = ((f u : ℂ) * α u * (z * z ^ (f u - 1))) / (1 - α u * z ^ f u) := by
            rw [hzpow]; ring
      _ = -z * (-(α u * (f u : ℂ) * z ^ (f u - 1)) / (1 - α u * z ^ f u)) := by ring
  rwa [hval] at hsum

/-- Distinct evaluation points in `Metric.ball 0 r` force a polynomial vanishing on `ball 0 r`
to be identically zero. -/
lemma poly_eq_zero_of_eval_eq_zero_on_ball {P : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (hball : ∀ w : ℂ, ‖w‖ < r → P.eval w = 0) :
    P = 0 := by
  let pts : Fin (P.natDegree + 1) → ℂ := fun n => ((r / 2 : ℝ) : ℂ) / ((n : ℕ) + 1 : ℂ)
  have hinj : Function.Injective pts := by
    intro a b hab
    dsimp [pts] at hab
    have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (half_pos hr).ne'
    have ha_ne : ((a : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have hb_ne : ((b : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    have hmul : ((r / 2 : ℝ) : ℂ) * ((b : ℕ) + 1 : ℂ) =
        ((r / 2 : ℝ) : ℂ) * ((a : ℕ) + 1 : ℂ) := by
      exact (div_eq_div_iff ha_ne hb_ne).mp hab
    have hnat : ((b : ℕ) + 1 : ℂ) = ((a : ℕ) + 1 : ℂ) := mul_left_cancel₀ hr2 hmul
    have hnat' : (b : ℕ) + 1 = (a : ℕ) + 1 := by exact_mod_cast hnat
    exact Fin.ext (by omega)
  let S : Finset ℂ := Finset.univ.image pts
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S ?_ (by omega)
  intro w hw
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hw
  apply hball
  dsimp [pts]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
  have hden : (1 : ℝ) ≤ ‖((n : ℕ) + 1 : ℂ)‖ := by
    have : ((n : ℕ) + 1 : ℂ) = (((n : ℕ) + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos (n : ℕ)
  calc
    (r / 2) / ‖((n : ℕ) + 1 : ℂ)‖ ≤ (r / 2) / 1 :=
      div_le_div_of_nonneg_left (half_pos hr).le zero_lt_one hden
    _ < r := by linarith

/-- Two polynomials `P₁, P₂ ∈ ℂ[X]` with `P₁(0) = P₂(0) = 1`, `P₂(z) ≠ 0` on `‖z‖ < r`, and
`P₁' P₂ - P₁ P₂' = 0` are equal. -/
lemma poly_eq_of_deriv_mul_eq {P₁ P₂ : ℂ[X]} {r : ℝ} (hr : 0 < r)
    (h0₁ : P₁.eval 0 = 1) (h0₂ : P₂.eval 0 = 1)
    (hne₂ : ∀ w : ℂ, ‖w‖ < r → P₂.eval w ≠ 0)
    (hwronsk : P₁.derivative * P₂ - P₁ * P₂.derivative = 0) :
    P₁ = P₂ := by
  let F : ℂ → ℂ := fun w => P₁.eval w / P₂.eval w
  have hfderiv : ∀ w ∈ Metric.ball (0 : ℂ) r,
      fderivWithin ℂ F (Metric.ball (0 : ℂ) r) w = 0 := by
    intro w hw
    have hw_norm : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hP₂w : P₂.eval w ≠ 0 := hne₂ w hw_norm
    have hdF : HasDerivAt F
        ((P₁.derivative.eval w * P₂.eval w - P₁.eval w * P₂.derivative.eval w) /
          (P₂.eval w) ^ 2) w :=
      (P₁.hasDerivAt w).div (P₂.hasDerivAt w) hP₂w
    have hnum : P₁.derivative.eval w * P₂.eval w - P₁.eval w * P₂.derivative.eval w = 0 := by
      have := congrArg (fun Q : ℂ[X] => Q.eval w) hwronsk
      simpa using this
    rw [hnum, zero_div] at hdF
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
    simp [hdF.hasFDerivAt.fderiv]
  have hdiffOn : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hw_norm : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact ((P₁.differentiableAt.div P₂.differentiableAt (hne₂ w hw_norm)).differentiableWithinAt)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [hr]
  have hconst : ∀ w ∈ Metric.ball (0 : ℂ) r, F w = F 0 := fun w hw =>
    (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero hdiffOn hfderiv hw h0_mem
  have hF0 : F 0 = 1 := by simp [F, h0₁, h0₂]
  have hsub : P₁ - P₂ = 0 := by
    refine poly_eq_zero_of_eval_eq_zero_on_ball hr fun w hw => ?_
    have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hFw : P₁.eval w / P₂.eval w = 1 := (hconst w hw_mem).trans hF0
    have hP₂w : P₂.eval w ≠ 0 := hne₂ w hw
    have heq : P₁.eval w = P₂.eval w := (div_eq_one_iff_eq hP₂w).mp hFw
    simp [heq]
  exact sub_eq_zero.mp hsub

/-- Equality of grouped traces `eulerGroupedTrace` for all `k ≥ 1` forces equality of
`eulerFactorPoly`. -/
lemma eulerFactorPoly_eq_of_groupedTrace_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (f₁ : ι₁ → ℕ) (α₁ : ι₁ → ℂ)
    (s₂ : Finset ι₂) (f₂ : ι₂ → ℕ) (α₂ : ι₂ → ℂ)
    {q : ℝ} (hq : 1 < q)
    (hf₁ : ∀ u ∈ s₁, 1 ≤ f₁ u) (hf₂ : ∀ u ∈ s₂, 1 ≤ f₂ u)
    (hα₁ : ∀ u ∈ s₁, ‖α₁ u‖ < (Real.sqrt q) ^ (f₁ u))
    (hα₂ : ∀ u ∈ s₂, ‖α₂ u‖ < (Real.sqrt q) ^ (f₂ u))
    (htrace : ∀ k : ℕ, 1 ≤ k → eulerGroupedTrace s₁ f₁ α₁ k = eulerGroupedTrace s₂ f₂ α₂ k) :
    eulerFactorPoly s₁ f₁ α₁ = eulerFactorPoly s₂ f₂ α₂ := by
  have hr : 0 < (Real.sqrt q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  set P₁ := eulerFactorPoly s₁ f₁ α₁
  set P₂ := eulerFactorPoly s₂ f₂ α₂
  have hXwronsk : (-Polynomial.X * P₁.derivative) * P₂ - P₁ * (-Polynomial.X * P₂.derivative) = 0 := by
    refine poly_eq_zero_of_eval_eq_zero_on_ball hr fun z hz => ?_
    have hz_le : ‖z‖ ≤ (Real.sqrt q)⁻¹ := hz.le
    have hs₁ := eulerFactorPoly_logDeriv_hasSum s₁ f₁ α₁ hq hf₁ hα₁ hz_le
    have hs₂ := eulerFactorPoly_logDeriv_hasSum s₂ f₂ α₂ hq hf₂ hα₂ hz_le
    have hfun : (fun k : ℕ => if 1 ≤ k then eulerGroupedTrace s₁ f₁ α₁ k * z ^ k else 0) =
        (fun k : ℕ => if 1 ≤ k then eulerGroupedTrace s₂ f₂ α₂ k * z ^ k else 0) := by
      funext k
      by_cases hk : 1 ≤ k
      · simp [hk, htrace k hk]
      · simp [hk]
    rw [hfun] at hs₁
    have hdiv_eq : -z * P₁.derivative.eval z / P₁.eval z =
        -z * P₂.derivative.eval z / P₂.eval z := hs₁.unique hs₂
    have hP₁z : P₁.eval z ≠ 0 := eulerFactorPoly_eval_ne_zero s₁ f₁ α₁ hq hf₁ hα₁ hz_le
    have hP₂z : P₂.eval z ≠ 0 := eulerFactorPoly_eval_ne_zero s₂ f₂ α₂ hq hf₂ hα₂ hz_le
    have hcross : (-z * P₁.derivative.eval z) * P₂.eval z =
        (-z * P₂.derivative.eval z) * P₁.eval z := (div_eq_div_iff hP₁z hP₂z).mp hdiv_eq
    simp only [eval_sub, eval_mul, eval_neg, eval_X]
    linear_combination hcross
  have hwronsk : P₁.derivative * P₂ - P₁ * P₂.derivative = 0 := by
    have hfactor : (-Polynomial.X) * (P₁.derivative * P₂ - P₁ * P₂.derivative) = 0 := by
      linear_combination hXwronsk
    have hX_ne : (-Polynomial.X : ℂ[X]) ≠ 0 := neg_ne_zero.mpr Polynomial.X_ne_zero
    exact (mul_eq_zero.mp hfactor).resolve_left hX_ne
  exact poly_eq_of_deriv_mul_eq hr
    (eulerFactorPoly_eval_zero s₁ f₁ α₁ hf₁)
    (eulerFactorPoly_eval_zero s₂ f₂ α₂ hf₂)
    (fun w hw => eulerFactorPoly_eval_ne_zero s₂ f₂ α₂ hq hf₂ hα₂ hw.le)
    hwronsk

end EulerFactorLogDeriv

/-! ## 2. Specialization to `inducedSatakePoly` and `relInducedSatakePoly` -/

lemma inducedSatakePoly_eq_eulerFactorPoly
    {E : Type*} [Field E] [NumberField E] {m : ℕ} (π : GlobalSatakeFamily E m) (p : ℕ) :
    inducedSatakePoly π p =
      eulerFactorPoly (pPlaces E p ×ˢ (Finset.univ : Finset (Fin m)))
        (fun u => u.1.f) (fun u => π.satake u.1 u.2) := by
  unfold inducedSatakePoly eulerFactorPoly
  rw [Finset.prod_product]

lemma groupedSatakeTrace_eq_eulerGroupedTrace
    {E : Type*} [Field E] [NumberField E] {m : ℕ} (π : GlobalSatakeFamily E m) (p k : ℕ) :
    groupedSatakeTrace π p k =
      eulerGroupedTrace (pPlaces E p ×ˢ (Finset.univ : Finset (Fin m)))
        (fun u => u.1.f) (fun u => π.satake u.1 u.2) k := by
  unfold groupedSatakeTrace eulerGroupedTrace localSatakeTrace
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hdiv : v.f ∣ k
  · simp [hdiv, Finset.mul_sum]
  · simp [hdiv]

/-- Equality of `groupedSatakeTrace` at a good prime `p` forces equality of `inducedSatakePoly`. -/
theorem inducedSatakePoly_eq_of_groupedSatakeTrace_eq
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    {m₁ m₂ : ℕ} (π₁ : GlobalSatakeFamily E₁ m₁) (π₂ : GlobalSatakeFamily E₂ m₂)
    {p : ℕ} (hp : Nat.Prime p)
    (hp₁ : p ∉ π₁.badPrimes) (hp₂ : p ∉ π₂.badPrimes)
    (htrace : ∀ k : ℕ, 1 ≤ k → groupedSatakeTrace π₁ p k = groupedSatakeTrace π₂ p k) :
    inducedSatakePoly π₁ p = inducedSatakePoly π₂ p := by
  rw [inducedSatakePoly_eq_eulerFactorPoly, inducedSatakePoly_eq_eulerFactorPoly]
  have hq : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine eulerFactorPoly_eq_of_groupedTrace_eq _ _ _ _ _ _ hq
    (fun u _ => u.1.f_pos) (fun u _ => u.1.f_pos) ?_ ?_ ?_
  · intro u hu
    have hvp : u.1.resPrime.val = p := mem_pPlaces.mp (Finset.mem_product.mp hu).1
    have hbad : u.1.resPrime.val ∉ π₁.badPrimes := hvp ▸ hp₁
    have hlt := π₁.norm_lt_sqrt u.1 u.2 hbad
    have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) = (p : ℝ) ^ u.1.f := by
      rw [u.1.absNorm_eq, hvp]
      push_cast
      rfl
    rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg p) u.1.f] at hlt
  · intro u hu
    have hvp : u.1.resPrime.val = p := mem_pPlaces.mp (Finset.mem_product.mp hu).1
    have hbad : u.1.resPrime.val ∉ π₂.badPrimes := hvp ▸ hp₂
    have hlt := π₂.norm_lt_sqrt u.1 u.2 hbad
    have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) = (p : ℝ) ^ u.1.f := by
      rw [u.1.absNorm_eq, hvp]
      push_cast
      rfl
    rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg p) u.1.f] at hlt
  · intro k hk
    rw [← groupedSatakeTrace_eq_eulerGroupedTrace, ← groupedSatakeTrace_eq_eulerGroupedTrace]
    exact htrace k hk

lemma relInducedSatakePoly_eq_eulerFactorPoly
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m) (v : FinPlace F) :
    relInducedSatakePoly ι π v =
      eulerFactorPoly (overPlaces ι ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m)))
        (fun u => u.1.relF ι) (fun u => π.satake u.1 u.2) := by
  unfold relInducedSatakePoly eulerFactorPoly
  rw [Finset.prod_product]

lemma relGroupedSatakeTrace_eq_eulerGroupedTrace
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m) (v : FinPlace F) (k : ℕ) :
    relGroupedSatakeTrace ι π v k =
      eulerGroupedTrace (overPlaces ι ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m)))
        (fun u => u.1.relF ι) (fun u => π.satake u.1 u.2) k := by
  unfold relGroupedSatakeTrace eulerGroupedTrace localSatakeTrace
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hdiv : w.relF ι ∣ k
  · simp [hdiv, Finset.mul_sum]
  · simp [hdiv]

lemma relInducedSatakePoly_bounds
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m) (v : FinPlace F)
    (hv : v.resPrime.val ∉ π.badPrimes) :
    (∀ u ∈ overPlaces ι ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m)),
      1 ≤ u.1.relF ι) ∧
    (∀ u ∈ overPlaces ι ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m)),
      ‖π.satake u.1 u.2‖ < (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)) ^ (u.1.relF ι)) := by
  refine ⟨fun u _ => u.1.relF_pos ι, fun u hu => ?_⟩
  have hcomap : u.1.comap ι = v := by
    simpa using (mem_overPlaces.mp (Finset.mem_product.mp hu).1)
  have hres : u.1.resPrime = v.resPrime := by
    rw [← hcomap, FinPlace.resPrime_comap]
  have hbad : u.1.resPrime.val ∉ π.badPrimes := hres ▸ hv
  have hlt := π.norm_lt_sqrt u.1 u.2 hbad
  have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (u.1.relF ι) := by
    rw [FinPlace.absNorm_relF hcomap]
    push_cast
    rfl
  rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg _) (u.1.relF ι)] at hlt

/-! ## 3. Circle reflection on `‖z‖ = q_v⁻¹` and finite `j = 0` character-probe recovery -/

/-- Conjugate-reciprocal polynomial of degree bound `d` with respect to the circle `‖z‖ = q⁻¹`. -/
def conjRecipPoly (d : ℕ) (q : ℝ) (Q : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (starRingEnd ℂ (Q.coeff j) * (((q : ℂ) ^ 2)⁻¹) ^ j) *
      Polynomial.X ^ (d - j)

lemma conjRecipPoly_natDegree_le (d : ℕ) (q : ℝ) (Q : ℂ[X]) :
    (conjRecipPoly d q Q).natDegree ≤ d := by
  unfold conjRecipPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le d j)

lemma conjRecipPoly_eval (d : ℕ) (q : ℝ) {Q : ℂ[X]} (hQ : Q.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (conjRecipPoly d q Q).eval z =
      z ^ d * starRingEnd ℂ (Q.eval (starRingEnd ℂ (((q : ℂ) ^ 2 * z)⁻¹))) := by
  unfold conjRecipPoly
  rw [Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconj_inv : starRingEnd ℂ (starRingEnd ℂ (((q : ℂ) ^ 2 * z)⁻¹)) =
      ((q : ℂ) ^ 2 * z)⁻¹ := Complex.conj_conj _
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, hconj_inv]
  have hcancel : z ^ d * (((q : ℂ) ^ 2 * z)⁻¹) ^ j =
      (((q : ℂ) ^ 2)⁻¹) ^ j * z ^ (d - j) := by
    rw [mul_inv, mul_pow]
    have hzd : z ^ d = z ^ (d - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjd]
    rw [hzd]
    have hzz : z ^ j * (z⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    calc
      z ^ (d - j) * z ^ j * ((((q : ℂ) ^ 2)⁻¹) ^ j * (z⁻¹) ^ j)
          = (((q : ℂ) ^ 2)⁻¹) ^ j * z ^ (d - j) * (z ^ j * (z⁻¹) ^ j) := by ring
      _ = (((q : ℂ) ^ 2)⁻¹) ^ j * z ^ (d - j) := by rw [hzz, mul_one]
  linear_combination (starRingEnd ℂ (Q.coeff j)) * hcancel.symm

lemma natDegree_X_mul_derivative_le (P : ℂ[X]) :
    (-Polynomial.X * P.derivative).natDegree ≤ P.natDegree := by
  rw [neg_mul, Polynomial.natDegree_neg]
  by_cases hP : P.derivative = 0
  · simp [hP]
  · have h0 : P.natDegree ≠ 0 := by
      intro hdeg0
      exact hP (Polynomial.derivative_of_natDegree_zero hdeg0)
    calc
      (Polynomial.X * P.derivative).natDegree
          = 1 + P.derivative.natDegree := by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP, Polynomial.natDegree_X]
      _ ≤ 1 + (P.natDegree - 1) := Nat.add_le_add_left (Polynomial.natDegree_derivative_le P) 1
      _ = P.natDegree := by omega

/-- Core circle-reflection recovery theorem on `‖z‖ = qNat⁻¹`: equality of the real parts of the
logarithmic-derivative power series at `ℓ ≥ 4D + 1` root-of-unity points `conj(ζ^a) / qNat`
forces equality of two Satake-type `eulerFactorPoly` polynomials of degree `≤ D`. -/
theorem eulerFactorPoly_eq_of_circle_re_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (f₁ : ι₁ → ℕ) (α₁ : ι₁ → ℂ)
    (s₂ : Finset ι₂) (f₂ : ι₂ → ℕ) (α₂ : ι₂ → ℂ)
    {qNat : ℕ} (hqNat_gt : 1 < qNat)
    (hf₁ : ∀ u ∈ s₁, 1 ≤ f₁ u)
    (hα₁ : ∀ u ∈ s₁, ‖α₁ u‖ < (Real.sqrt (qNat : ℝ)) ^ (f₁ u))
    (hf₂ : ∀ u ∈ s₂, 1 ≤ f₂ u)
    (hα₂ : ∀ u ∈ s₂, ‖α₂ u‖ < (Real.sqrt (qNat : ℝ)) ^ (f₂ u))
    {D ℓ : ℕ}
    (hdeg₁ : (eulerFactorPoly s₁ f₁ α₁).natDegree ≤ D)
    (hdeg₂ : (eulerFactorPoly s₂ f₂ α₂).natDegree ≤ D)
    (hℓ : 4 * D + 1 ≤ ℓ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ℓ)
    (h_series_re : ∀ a : Fin ℓ,
      (∑' k : ℕ, if 1 ≤ k then
        eulerGroupedTrace s₁ f₁ α₁ k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
      else 0).re =
      (∑' k : ℕ, if 1 ≤ k then
        eulerGroupedTrace s₂ f₂ α₂ k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
      else 0).re) :
    eulerFactorPoly s₁ f₁ α₁ = eulerFactorPoly s₂ f₂ α₂ := by
  set q : ℝ := (qNat : ℝ)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast hqNat_gt
  have hq_pos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsq_gt_one : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  set P₁ : ℂ[X] := eulerFactorPoly s₁ f₁ α₁
  set P₂ : ℂ[X] := eulerFactorPoly s₂ f₂ α₂
  have hP₁_0 : P₁.eval 0 = 1 := eulerFactorPoly_eval_zero _ _ _ hf₁
  have hP₂_0 : P₂.eval 0 = 1 := eulerFactorPoly_eval_zero _ _ _ hf₂
  have hP₁_ne : ∀ z : ℂ, ‖z‖ ≤ (Real.sqrt q)⁻¹ → P₁.eval z ≠ 0 :=
    fun z hz => eulerFactorPoly_eval_ne_zero _ _ _ hq hf₁ hα₁ hz
  have hP₂_ne : ∀ z : ℂ, ‖z‖ ≤ (Real.sqrt q)⁻¹ → P₂.eval z ≠ 0 :=
    fun z hz => eulerFactorPoly_eval_ne_zero _ _ _ hq hf₂ hα₂ hz
  have hP₁_nz : P₁ ≠ 0 := fun h => by simp [h] at hP₁_0
  have hP₂_nz : P₂ ≠ 0 := fun h => by simp [h] at hP₂_0
  set M : ℂ[X] := P₁ * P₂
  have hM_nz : M ≠ 0 := mul_ne_zero hP₁_nz hP₂_nz
  have hM_0 : M.eval 0 = 1 := by simp [M, hP₁_0, hP₂_0]
  have hM_ne : ∀ z : ℂ, ‖z‖ ≤ (Real.sqrt q)⁻¹ → M.eval z ≠ 0 := fun z hz => by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (hP₁_ne z hz) (hP₂_ne z hz)
  set d : ℕ := M.natDegree
  have hd_eq : d = P₁.natDegree + P₂.natDegree := Polynomial.natDegree_mul hP₁_nz hP₂_nz
  have hd_le : d ≤ 2 * D := by omega
  set A_poly₁ : ℂ[X] := -Polynomial.X * P₁.derivative
  set A_poly₂ : ℂ[X] := -Polynomial.X * P₂.derivative
  set N : ℂ[X] := A_poly₁ * P₂ - A_poly₂ * P₁
  have hN_0 : N.eval 0 = 0 := by simp [N, A_poly₁, A_poly₂]
  have hN_deg : N.natDegree ≤ d := by
    have hA₁_deg : A_poly₁.natDegree ≤ P₁.natDegree := natDegree_X_mul_derivative_le P₁
    have hA₂_deg : A_poly₂.natDegree ≤ P₂.natDegree := natDegree_X_mul_derivative_le P₂
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  set S : ℂ[X] := N * conjRecipPoly d q M + M * conjRecipPoly d q N
  have hS_deg : S.natDegree ≤ 2 * d := by
    have hMr_deg := conjRecipPoly_natDegree_le d q M
    have hNr_deg := conjRecipPoly_natDegree_le d q N
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by change M.natDegree + _ ≤ _; omega)
  have hℓ_pos : 0 < ℓ := by omega
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ ℓ = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hℓ_pos.ne').mp hpow
  let pts : Fin ℓ → ℂ := fun a => starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    dsimp [pts] at hab
    have hqC_ne : (qNat : ℂ) ≠ 0 := by exact_mod_cast (by omega : qNat ≠ 0)
    have hconj_eq : starRingEnd ℂ (ζ ^ (a : ℕ)) = starRingEnd ℂ (ζ ^ (b : ℕ)) :=
      div_left_inj' hqC_ne |>.mp hab
    have hpow_eq : ζ ^ (a : ℕ) = ζ ^ (b : ℕ) :=
      (starRingEnd ℂ).injective hconj_eq
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hpow_eq)
  have hS_zero_at : ∀ a : Fin ℓ, S.eval (pts a) = 0 := by
    intro a
    set z : ℂ := pts a
    have hz_norm : ‖z‖ = q⁻¹ := by
      dsimp [z, pts, q]
      rw [norm_div, RingHomIsometric.norm_map, norm_pow, hζ_norm, one_pow,
        Complex.norm_natCast, one_div]
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz_norm
      exact (inv_pos.mpr hq_pos).ne' hz_norm.symm
    have hz_le : ‖z‖ ≤ (Real.sqrt q)⁻¹ := by
      rw [hz_norm]
      refine inv_anti₀ hsq_pos (le_of_lt ?_)
      calc
        Real.sqrt q < Real.sqrt q * Real.sqrt q := lt_mul_of_one_lt_right hsq_pos hsq_gt_one
        _ = q := Real.mul_self_sqrt hq_pos.le
    have hr_re : (A_poly₁.eval z / P₁.eval z).re = (A_poly₂.eval z / P₂.eval z).re := by
      have hs₁ := eulerFactorPoly_logDeriv_hasSum s₁ f₁ α₁ hq hf₁ hα₁ hz_le
      have hs₂ := eulerFactorPoly_logDeriv_hasSum s₂ f₂ α₂ hq hf₂ hα₂ hz_le
      have ht₁ : (∑' k : ℕ, if 1 ≤ k then eulerGroupedTrace s₁ f₁ α₁ k * z ^ k else 0) =
          A_poly₁.eval z / P₁.eval z := by
        simpa [A_poly₁, P₁] using hs₁.tsum_eq
      have ht₂ : (∑' k : ℕ, if 1 ≤ k then eulerGroupedTrace s₂ f₂ α₂ k * z ^ k else 0) =
          A_poly₂.eval z / P₂.eval z := by
        simpa [A_poly₂, P₂] using hs₂.tsum_eq
      have hre := h_series_re a
      change (∑' k : ℕ, if 1 ≤ k then eulerGroupedTrace s₁ f₁ α₁ k * z ^ k else 0).re =
        (∑' k : ℕ, if 1 ≤ k then eulerGroupedTrace s₂ f₂ α₂ k * z ^ k else 0).re at hre
      rwa [ht₁, ht₂] at hre
    have hNM_re : (N.eval z / M.eval z).re = 0 := by
      have hfrac : N.eval z / M.eval z =
          A_poly₁.eval z / P₁.eval z - A_poly₂.eval z / P₂.eval z := by
        simp only [N, M, eval_sub, eval_mul]
        field_simp [hP₁_ne z hz_le, hP₂_ne z hz_le]
      rw [hfrac, Complex.sub_re, hr_re, sub_self]
    have hcircle : starRingEnd ℂ (((q : ℂ) ^ 2 * z)⁻¹) = z := by
      have hzz : z * starRingEnd ℂ z = ((q : ℂ) ^ 2)⁻¹ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
        push_cast
        field_simp [hq_pos.ne']
      have hq2_ne : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq_pos.ne')
      have hprod : ((q : ℂ) ^ 2 * z) * starRingEnd ℂ z = 1 := by
        calc
          ((q : ℂ) ^ 2 * z) * starRingEnd ℂ z
              = (q : ℂ) ^ 2 * (z * starRingEnd ℂ z) := by ring
          _ = (q : ℂ) ^ 2 * ((q : ℂ) ^ 2)⁻¹ := by rw [hzz]
          _ = 1 := mul_inv_cancel₀ hq2_ne
      have hinv : ((q : ℂ) ^ 2 * z)⁻¹ = starRingEnd ℂ z :=
        inv_eq_of_mul_eq_one_right hprod
      rw [hinv, Complex.conj_conj]
    have hMr : (conjRecipPoly d q M).eval z = z ^ d * starRingEnd ℂ (M.eval z) := by
      rw [conjRecipPoly_eval d q le_rfl hz_ne, hcircle]
    have hNr : (conjRecipPoly d q N).eval z = z ^ d * starRingEnd ℂ (N.eval z) := by
      rw [conjRecipPoly_eval d q hN_deg hz_ne, hcircle]
    simp only [S, eval_add, eval_mul, hMr, hNr]
    have hsum_conj : N.eval z * starRingEnd ℂ (M.eval z) +
        M.eval z * starRingEnd ℂ (N.eval z) = 0 := by
      have hMz_ne : M.eval z ≠ 0 := hM_ne z hz_le
      have hnormSq_ne : (Complex.normSq (M.eval z) : ℂ) ≠ 0 := by
        exact_mod_cast (Complex.normSq_pos.mpr hMz_ne).ne'
      have hdiv_add : N.eval z / M.eval z + starRingEnd ℂ (N.eval z / M.eval z) = 0 := by
        rw [Complex.add_conj, hNM_re]
        simp
      rw [map_div₀] at hdiv_add
      have hmul := congrArg (fun w : ℂ => w * (M.eval z * starRingEnd ℂ (M.eval z))) hdiv_add
      have hMz_conj_ne : starRingEnd ℂ (M.eval z) ≠ 0 :=
        (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hMz_ne
      calc
        N.eval z * starRingEnd ℂ (M.eval z) + M.eval z * starRingEnd ℂ (N.eval z)
            = (N.eval z / M.eval z + starRingEnd ℂ (N.eval z) / starRingEnd ℂ (M.eval z)) *
                (M.eval z * starRingEnd ℂ (M.eval z)) := by
              field_simp [hMz_ne, hMz_conj_ne]
        _ = 0 := by simpa using hmul
    calc
      N.eval z * (z ^ d * starRingEnd ℂ (M.eval z)) +
          M.eval z * (z ^ d * starRingEnd ℂ (N.eval z))
          = z ^ d * (N.eval z * starRingEnd ℂ (M.eval z) +
              M.eval z * starRingEnd ℂ (N.eval z)) := by ring
      _ = 0 := by rw [hsum_conj, mul_zero]
  have hS_eq_zero : S = 0 := by
    let T : Finset ℂ := Finset.univ.image pts
    have hT_card : T.card = ℓ := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' S T ?_ (by omega)
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact hS_zero_at a
  have hcop : IsCoprime M (conjRecipPoly d q M) := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h => hM_nz h.1) ?_
    intro G hG_nunit hG_nz hGM hGMr
    have hG_deg_ne : G.degree ≠ 0 :=
      mt Polynomial.isUnit_iff_degree_eq_zero.mpr hG_nunit
    obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root G hG_deg_ne
    change G.eval w = 0 at hw_root
    obtain ⟨Q₁, hQ₁⟩ := hGM
    obtain ⟨Q₂, hQ₂⟩ := hGMr
    have hMw : M.eval w = 0 := by
      rw [hQ₁, Polynomial.eval_mul, hw_root, zero_mul]
    have hMrw : (conjRecipPoly d q M).eval w = 0 := by
      rw [hQ₂, Polynomial.eval_mul, hw_root, zero_mul]
    have hw_gt : (Real.sqrt q)⁻¹ < ‖w‖ := by
      by_contra hle
      exact hM_ne w (le_of_not_gt hle) hMw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_gt
      exact not_lt_of_ge (inv_pos.mpr hsq_pos).le hw_gt
    rw [conjRecipPoly_eval d q le_rfl hw_ne] at hMrw
    have hw_pow_ne : w ^ d ≠ 0 := pow_ne_zero d hw_ne
    have hconj_zero : starRingEnd ℂ (M.eval (starRingEnd ℂ (((q : ℂ) ^ 2 * w)⁻¹))) = 0 :=
      (mul_eq_zero.mp hMrw).resolve_left hw_pow_ne
    have hval_zero : M.eval (starRingEnd ℂ (((q : ℂ) ^ 2 * w)⁻¹)) = 0 :=
      (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hconj_zero
    have hinv_le : ‖starRingEnd ℂ (((q : ℂ) ^ 2 * w)⁻¹)‖ ≤ (Real.sqrt q)⁻¹ := by
      rw [RingHomIsometric.norm_map, norm_inv, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq_pos.le]
      have hq2w_ge : Real.sqrt q ≤ q ^ 2 * ‖w‖ := by
        have h1 : q ^ 2 * (Real.sqrt q)⁻¹ ≤ q ^ 2 * ‖w‖ :=
          mul_le_mul_of_nonneg_left hw_gt.le (sq_nonneg q)
        have h2 : Real.sqrt q ≤ q ^ 2 * (Real.sqrt q)⁻¹ := by
          rw [le_mul_inv_iff₀ hsq_pos]
          calc
            Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
            _ ≤ q * q := le_mul_of_one_le_right hq_pos.le hq.le
            _ = q ^ 2 := (sq q).symm
        exact h2.trans h1
      exact inv_anti₀ hsq_pos hq2w_ge
    exact hM_ne _ hinv_le hval_zero
  have hM_dvd_N : M ∣ N := by
    have hdvd_mul : M ∣ N * conjRecipPoly d q M := by
      refine ⟨-conjRecipPoly d q N, ?_⟩
      linear_combination hS_eq_zero
    exact hcop.dvd_of_dvd_mul_right hdvd_mul
  obtain ⟨C_poly, hN_eq⟩ := hM_dvd_N
  have hC_zero : C_poly = 0 := by
    by_contra hC_nz
    have hdeg_add : N.natDegree = d + C_poly.natDegree := by
      rw [hN_eq, Polynomial.natDegree_mul hM_nz hC_nz]
    have hC_deg0 : C_poly.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hC_deg0] at hN_eq
    have hev0 := congrArg (Polynomial.eval 0) hN_eq
    rw [hN_0, Polynomial.eval_mul, hM_0, one_mul, Polynomial.eval_C] at hev0
    exact hC_nz ((Polynomial.eq_C_of_natDegree_eq_zero hC_deg0).trans (by simp [← hev0]))
  have hN_zero : N = 0 := by rw [hN_eq, hC_zero, mul_zero]
  have hwronsk : P₁.derivative * P₂ - P₁ * P₂.derivative = 0 := by
    have hfactor : (-Polynomial.X) * (P₁.derivative * P₂ - P₁ * P₂.derivative) = 0 := by
      linear_combination hN_zero
    exact (mul_eq_zero.mp hfactor).resolve_left (neg_ne_zero.mpr Polynomial.X_ne_zero)
  exact poly_eq_of_deriv_mul_eq (inv_pos.mpr hsq_pos) hP₁_0 hP₂_0
    (fun w hw => hP₂_ne w hw.le) hwronsk

/-! ## 4. Derived Single-Prime and Single-Place Omission Identities from Linked Kernels -/

lemma cpow_neg_nat_mul_ofReal {N k : ℕ} (hN : 0 < N) (σ : ℝ) :
    (N : ℂ) ^ (-(k : ℂ) * (σ : ℂ)) = ((((N : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne'),
    show ((N : ℕ) : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hN_pos.le,
    Real.rpow_def_of_pos hN_pos, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma reg_diff_eq_and_residue_eq_zero_of_real_ray
    {f : ℂ → ℂ} {g : ℝ → ℂ} {δ : ℂ}
    (hf : ContinuousAt f 1) (hg : ContinuousAt g 1)
    (hray : ∀ σ : ℝ, 1 < σ → f (σ : ℂ) + δ / ((σ : ℂ) - 1) ^ 2 = g σ) :
    δ = 0 ∧ f 1 = g 1 := by
  let seq : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hseq_gt : ∀ n : ℕ, 1 < seq n := fun n => by
    dsimp [seq]
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [seq] using tendsto_const_nhds.add hinv
  have hseqC_tendsto : Tendsto (fun n : ℕ => (seq n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hseq_tendsto
  have hsq_tendsto : Tendsto (fun n : ℕ => ((seq n : ℂ) - 1) ^ 2) atTop (𝓝 (0 : ℂ)) := by
    have hsub := hseqC_tendsto.sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using (hsub.pow 2)
  have hf_seq : Tendsto (fun n : ℕ => f (seq n : ℂ)) atTop (𝓝 (f 1)) :=
    hf.tendsto.comp hseqC_tendsto
  have hg_seq : Tendsto (fun n : ℕ => g (seq n)) atTop (𝓝 (g 1)) :=
    hg.tendsto.comp hseq_tendsto
  have hmul_eq : ∀ n : ℕ,
      f (seq n : ℂ) * ((seq n : ℂ) - 1) ^ 2 + δ =
        g (seq n) * ((seq n : ℂ) - 1) ^ 2 := by
    intro n
    have hne : ((seq n : ℂ) - 1) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
      exact_mod_cast (hseq_gt n).ne'
    have hr := congrArg (fun w : ℂ => w * ((seq n : ℂ) - 1) ^ 2) (hray (seq n) (hseq_gt n))
    rw [add_mul, div_mul_cancel₀ _ hne] at hr
    exact hr
  have ht₁ : Tendsto (fun n : ℕ => f (seq n : ℂ) * ((seq n : ℂ) - 1) ^ 2 + δ) atTop (𝓝 δ) := by
    simpa using (hf_seq.mul hsq_tendsto).add tendsto_const_nhds
  have ht₂ : Tendsto (fun n : ℕ => g (seq n) * ((seq n : ℂ) - 1) ^ 2) atTop (𝓝 (0 : ℂ)) := by
    simpa using hg_seq.mul hsq_tendsto
  have hδ : δ = 0 := tendsto_nhds_unique ht₁ (ht₂.congr fun n => (hmul_eq n).symm)
  refine ⟨hδ, ?_⟩
  have hfg_seq : ∀ n : ℕ, f (seq n : ℂ) = g (seq n) := by
    intro n
    have hr := hray (seq n) (hseq_gt n)
    simpa [hδ] using hr
  exact tendsto_nhds_unique hf_seq (hg_seq.congr fun n => (hfg_seq n).symm)

/-- **Derived Rational-Prime Omission Identity**: subtracting a linked `p`-omitted
`PairCorrelationKernel` (`omitted = insert p A.omitted`) from `A` (`p ∉ A.omitted`) forces
`A.overlapResidue = A_omit.overlapResidue` and proves the `j = 0` local extraction formula at
`s = 1` directly from `dirichlet_eq`. -/
theorem pairCorrelationKernel_prime_omission_diff
    {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (π : GlobalSatakeFamily E m)
    (A A_omit : PairCorrelationKernel)
    {p : ℕ} (hp : Nat.Prime p)
    (hp_bad : p ∉ π.badPrimes)
    (hp_notMem : p ∉ A.omitted)
    (h_omit_set : A_omit.omitted = insert p A.omitted)
    (h_coeff_eq : ∀ q k : ℕ, A.groupedCoeff q k = A_omit.groupedCoeff q k)
    (h_coeff_p : ∀ k : ℕ, 1 ≤ k → A.groupedCoeff p k = groupedSatakeTrace π p k)
    (h_probe_eq : A.probeChar = A_omit.probeChar) :
    A.overlapResidue = A_omit.overlapResidue ∧
    A.secondaryConst 0 - A_omit.secondaryConst 0 =
      ((Real.log p : ℂ) ^ 2) *
        ∑' k : ℕ, if 1 ≤ k then
          groupedSatakeTrace π p k * (starRingEnd ℂ (A.probeChar p) / (p : ℂ)) ^ k
        else 0 := by
  classical
  set sIdx := pPlaces E p ×ˢ (Finset.univ : Finset (Fin m))
  set P := eulerFactorPoly sIdx (fun u => u.1.f) (fun u => π.satake u.1 u.2)
  have hq : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hf_idx : ∀ u ∈ sIdx, 1 ≤ u.1.f := fun u _ => u.1.f_pos
  have hα_idx : ∀ u ∈ sIdx, ‖π.satake u.1 u.2‖ < (Real.sqrt (p : ℝ)) ^ u.1.f := by
    intro u hu
    have hvp : u.1.resPrime.val = p := mem_pPlaces.mp (Finset.mem_product.mp hu).1
    have hbad : u.1.resPrime.val ∉ π.badPrimes := hvp ▸ hp_bad
    have hlt := π.norm_lt_sqrt u.1 u.2 hbad
    have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) = (p : ℝ) ^ u.1.f := by
      rw [u.1.absNorm_eq, hvp]
      push_cast
      rfl
    rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg p) u.1.f] at hlt
  let zOf : ℝ → ℂ := fun σ => starRingEnd ℂ (A.probeChar p) * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hz_le : ∀ σ : ℝ, 1 ≤ σ → ‖zOf σ‖ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
    intro σ hσ
    dsimp [zOf]
    rw [norm_mul, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    have h1 : ‖A.probeChar p‖ ≤ 1 := A.probe_norm_le_one p
    have h2 : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    have h3 : (p : ℝ) ^ (-1 : ℝ) ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg_one]
      refine inv_anti₀ hsq_pos ?_
      have hsq_gt : 1 < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt zero_le_one]
        linarith
      exact (lt_mul_of_one_lt_right hsq_pos hsq_gt).le.trans_eq (Real.mul_self_sqrt hq_pos.le)
    calc
      ‖A.probeChar p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq_pos.le _)
      _ ≤ (Real.sqrt (p : ℝ))⁻¹ := by linarith
  let g : ℝ → ℂ := fun σ =>
    ((Real.log p : ℂ) ^ 2) * (-zOf σ * P.derivative.eval (zOf σ) / P.eval (zOf σ))
  have hzOf_cont : ContinuousAt zOf 1 := by
    unfold zOf
    refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    exact ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl hq_pos.ne')
  have hP1_ne : P.eval (zOf 1) ≠ 0 :=
    eulerFactorPoly_eval_ne_zero sIdx _ _ hq hf_idx hα_idx (hz_le 1 le_rfl)
  have hg_cont : ContinuousAt g 1 := by
    unfold g
    refine continuousAt_const.mul ?_
    exact ((hzOf_cont.neg.mul (P.derivative.continuousAt.comp hzOf_cont)).div
      (P.continuousAt.comp hzOf_cont) hP1_ne)
  have hf_cont : ContinuousAt (fun s : ℂ => A.regKernel s - A_omit.regKernel s) 1 :=
    A.analyticAt_reg_one.continuousAt.sub A_omit.analyticAt_reg_one.continuousAt
  have hray : ∀ σ : ℝ, 1 < σ →
      (A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
        (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2 = g σ := by
    intro σ hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hdiff_sum := (A.dirichlet_eq (σ : ℂ) hs_re).sub (A_omit.dirichlet_eq (σ : ℂ) hs_re)
    have hval_eq : (A.regKernel (σ : ℂ) + A.overlapResidue / ((σ : ℂ) - 1) ^ 2) -
        (A_omit.regKernel (σ : ℂ) + A_omit.overlapResidue / ((σ : ℂ) - 1) ^ 2) =
        (A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
          (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2 := by ring
    rw [hval_eq] at hdiff_sum
    let emb : ℕ → ℕ × ℕ := fun k => (p, k)
    have hemb_inj : Function.Injective emb := fun a b h => (Prod.mk.inj h).2
    have hsingle : HasSum
        (fun k : ℕ => ((Real.log p : ℂ) ^ 2) *
          (if 1 ≤ k then eulerGroupedTrace sIdx (fun u => u.1.f) (fun u => π.satake u.1 u.2) k *
            (zOf σ) ^ k else 0))
        ((A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
          (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2) := by
      have hpull := (Function.Injective.hasSum_iff hemb_inj ?_).mpr hdiff_sum
      · refine hpull.congr_fun fun k => ?_
        dsimp [emb]
        rw [h_omit_set, ← h_probe_eq]
        by_cases hk : 1 ≤ k
        · have h1 : Nat.Prime p ∧ p ∉ A.omitted ∧ 1 ≤ k := ⟨hp, hp_notMem, hk⟩
          have h2 : ¬(Nat.Prime p ∧ p ∉ insert p A.omitted ∧ 1 ≤ k) := by simp
          rw [ite_eq_left h1, ite_eq_right h2, sub_zero, ite_eq_left hk, h_coeff_p k hk,
            groupedSatakeTrace_eq_eulerGroupedTrace, cpow_neg_nat_mul_ofReal hp.pos σ]
          dsimp [zOf, sIdx]
          rw [mul_pow]
          ring
        · have h1 : ¬(Nat.Prime p ∧ p ∉ A.omitted ∧ 1 ≤ k) := by simp [hk]
          have h2 : ¬(Nat.Prime p ∧ p ∉ insert p A.omitted ∧ 1 ≤ k) := by simp [hk]
          rw [ite_eq_right h1, ite_eq_right h2, sub_zero, ite_eq_right hk, mul_zero]
      · intro qk hqk
        have hq_ne : qk.1 ≠ p := fun heq => hqk ⟨qk.2, Prod.ext heq.symm rfl⟩
        rw [h_omit_set, ← h_probe_eq, ← h_coeff_eq qk.1 qk.2]
        have hiff : (Nat.Prime qk.1 ∧ qk.1 ∉ insert p A.omitted ∧ 1 ≤ qk.2) ↔
            (Nat.Prime qk.1 ∧ qk.1 ∉ A.omitted ∧ 1 ≤ qk.2) := by
          simp [hq_ne]
        by_cases hc : Nat.Prime qk.1 ∧ qk.1 ∉ A.omitted ∧ 1 ≤ qk.2
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), sub_self]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc), sub_self]
    have hg_sum := (eulerFactorPoly_logDeriv_hasSum sIdx (fun u => u.1.f)
      (fun u => π.satake u.1 u.2) hq hf_idx hα_idx (hz_le σ hσ.le)).mul_left
      ((Real.log p : ℂ) ^ 2)
    exact hsingle.unique hg_sum
  obtain ⟨hres_sub, hval1⟩ := reg_diff_eq_and_residue_eq_zero_of_real_ray hf_cont hg_cont hray
  refine ⟨sub_eq_zero.mp hres_sub, ?_⟩
  have hsec : A.secondaryConst 0 - A_omit.secondaryConst 0 =
      A.regKernel 1 - A_omit.regKernel 1 := by
    simp [PairCorrelationKernel.secondaryConst]
  rw [hsec, hval1]
  have hs1 := eulerFactorPoly_logDeriv_hasSum sIdx (fun u => u.1.f)
    (fun u => π.satake u.1 u.2) hq hf_idx hα_idx (hz_le 1 le_rfl)
  have hz1 : zOf 1 = starRingEnd ℂ (A.probeChar p) / (p : ℂ) := by
    dsimp [zOf]
    rw [Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
  dsimp [g]
  rw [← hs1.tsum_eq, hz1]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : 1 ≤ k
  · simp [hk, groupedSatakeTrace_eq_eulerGroupedTrace, sIdx]
  · simp [hk]

/-- **Derived `F`-Place Omission Identity**: subtracting a linked `v`-omitted
`RelPairCorrelationKernel F` (`omitted = insert v A.omitted`) from `A` (`v ∉ A.omitted`) forces
`A.overlapResidue = A_omit.overlapResidue` and proves the `j = 0` relative local extraction
formula at `s = 1` directly from `dirichlet_eq`. -/
theorem relPairCorrelationKernel_place_omission_diff
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m)
    (A A_omit : RelPairCorrelationKernel F)
    (v : FinPlace F)
    (hv_bad : v.resPrime.val ∉ π.badPrimes)
    (hv_notMem : v ∉ A.omitted)
    (h_omit_set : A_omit.omitted = insert v A.omitted)
    (h_coeff_eq : ∀ (w : FinPlace F) (k : ℕ), A.relGroupedCoeff w k = A_omit.relGroupedCoeff w k)
    (h_coeff_v : ∀ k : ℕ, 1 ≤ k → A.relGroupedCoeff v k = relGroupedSatakeTrace ι π v k)
    (h_probe_eq : A.probeChar = A_omit.probeChar) :
    A.overlapResidue = A_omit.overlapResidue ∧
    A.secondaryConst 0 - A_omit.secondaryConst 0 =
      ((Real.log (Ideal.absNorm v.asIdeal) : ℂ) ^ 2) *
        ∑' k : ℕ, if 1 ≤ k then
          relGroupedSatakeTrace ι π v k *
            (starRingEnd ℂ (A.probeChar v) / (Ideal.absNorm v.asIdeal : ℂ)) ^ k
        else 0 := by
  classical
  set qNat : ℕ := Ideal.absNorm v.asIdeal
  have hqNat_gt : 1 < qNat := HeightOneSpectrum.one_lt_absNorm v
  have hqNat_pos : 0 < qNat := by omega
  set sIdx := overPlaces ι ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m))
  set P := eulerFactorPoly sIdx (fun u => u.1.relF ι) (fun u => π.satake u.1 u.2)
  have hq : (1 : ℝ) < (qNat : ℝ) := by exact_mod_cast hqNat_gt
  have hq_pos : (0 : ℝ) < (qNat : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (qNat : ℝ) := Real.sqrt_pos.mpr hq_pos
  obtain ⟨hf_idx, hα_idx⟩ := relInducedSatakePoly_bounds ι π v hv_bad
  let zOf : ℝ → ℂ := fun σ => starRingEnd ℂ (A.probeChar v) * (((qNat : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hz_le : ∀ σ : ℝ, 1 ≤ σ → ‖zOf σ‖ ≤ (Real.sqrt (qNat : ℝ))⁻¹ := by
    intro σ hσ
    dsimp [zOf]
    rw [norm_mul, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    have h1 : ‖A.probeChar v‖ ≤ 1 := A.probe_norm_le_one v
    have h2 : (qNat : ℝ) ^ (-σ) ≤ (qNat : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    have h3 : (qNat : ℝ) ^ (-1 : ℝ) ≤ (Real.sqrt (qNat : ℝ))⁻¹ := by
      rw [Real.rpow_neg_one]
      refine inv_anti₀ hsq_pos ?_
      have hsq_gt : 1 < Real.sqrt (qNat : ℝ) := by
        rw [Real.lt_sqrt zero_le_one]
        linarith
      exact (lt_mul_of_one_lt_right hsq_pos hsq_gt).le.trans_eq (Real.mul_self_sqrt hq_pos.le)
    calc
      ‖A.probeChar v‖ * (qNat : ℝ) ^ (-σ) ≤ 1 * (qNat : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq_pos.le _)
      _ ≤ (Real.sqrt (qNat : ℝ))⁻¹ := by linarith
  let g : ℝ → ℂ := fun σ =>
    ((Real.log qNat : ℂ) ^ 2) * (-zOf σ * P.derivative.eval (zOf σ) / P.eval (zOf σ))
  have hzOf_cont : ContinuousAt zOf 1 := by
    unfold zOf
    refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
    exact ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl hq_pos.ne')
  have hP1_ne : P.eval (zOf 1) ≠ 0 :=
    eulerFactorPoly_eval_ne_zero sIdx _ _ hq hf_idx hα_idx (hz_le 1 le_rfl)
  have hg_cont : ContinuousAt g 1 := by
    unfold g
    refine continuousAt_const.mul ?_
    exact ((hzOf_cont.neg.mul (P.derivative.continuousAt.comp hzOf_cont)).div
      (P.continuousAt.comp hzOf_cont) hP1_ne)
  have hf_cont : ContinuousAt (fun s : ℂ => A.regKernel s - A_omit.regKernel s) 1 :=
    A.analyticAt_reg_one.continuousAt.sub A_omit.analyticAt_reg_one.continuousAt
  have hray : ∀ σ : ℝ, 1 < σ →
      (A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
        (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2 = g σ := by
    intro σ hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hdiff_sum := (A.dirichlet_eq (σ : ℂ) hs_re).sub (A_omit.dirichlet_eq (σ : ℂ) hs_re)
    have hval_eq : (A.regKernel (σ : ℂ) + A.overlapResidue / ((σ : ℂ) - 1) ^ 2) -
        (A_omit.regKernel (σ : ℂ) + A_omit.overlapResidue / ((σ : ℂ) - 1) ^ 2) =
        (A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
          (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2 := by ring
    rw [hval_eq] at hdiff_sum
    let emb : ℕ → FinPlace F × ℕ := fun k => (v, k)
    have hemb_inj : Function.Injective emb := fun a b h => (Prod.mk.inj h).2
    have hsingle : HasSum
        (fun k : ℕ => ((Real.log qNat : ℂ) ^ 2) *
          (if 1 ≤ k then eulerGroupedTrace sIdx (fun u => u.1.relF ι) (fun u => π.satake u.1 u.2) k *
            (zOf σ) ^ k else 0))
        ((A.regKernel (σ : ℂ) - A_omit.regKernel (σ : ℂ)) +
          (A.overlapResidue - A_omit.overlapResidue) / ((σ : ℂ) - 1) ^ 2) := by
      have hpull := (Function.Injective.hasSum_iff hemb_inj ?_).mpr hdiff_sum
      · refine hpull.congr_fun fun k => ?_
        dsimp [emb, qNat]
        rw [h_omit_set, ← h_probe_eq]
        by_cases hk : 1 ≤ k
        · have h1 : v ∉ A.omitted ∧ 1 ≤ k := ⟨hv_notMem, hk⟩
          have h2 : ¬(v ∉ insert v A.omitted ∧ 1 ≤ k) := by simp
          rw [ite_eq_left h1, ite_eq_right h2, sub_zero, ite_eq_left hk, h_coeff_v k hk,
            relGroupedSatakeTrace_eq_eulerGroupedTrace, cpow_neg_nat_mul_ofReal hqNat_pos σ]
          dsimp [zOf, sIdx, qNat]
          rw [mul_pow]
          ring
        · have h1 : ¬(v ∉ A.omitted ∧ 1 ≤ k) := by simp [hk]
          have h2 : ¬(v ∉ insert v A.omitted ∧ 1 ≤ k) := by simp [hk]
          rw [ite_eq_right h1, ite_eq_right h2, sub_zero, ite_eq_right hk, mul_zero]
      · intro wk hwk
        have hw_ne : wk.1 ≠ v := fun heq => hwk ⟨wk.2, Prod.ext heq.symm rfl⟩
        rw [h_omit_set, ← h_probe_eq, ← h_coeff_eq wk.1 wk.2]
        have hiff : (wk.1 ∉ insert v A.omitted ∧ 1 ≤ wk.2) ↔
            (wk.1 ∉ A.omitted ∧ 1 ≤ wk.2) := by
          simp [hw_ne]
        by_cases hc : wk.1 ∉ A.omitted ∧ 1 ≤ wk.2
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), sub_self]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc), sub_self]
    have hg_sum := (eulerFactorPoly_logDeriv_hasSum sIdx (fun u => u.1.relF ι)
      (fun u => π.satake u.1 u.2) hq hf_idx hα_idx (hz_le σ hσ.le)).mul_left
      ((Real.log qNat : ℂ) ^ 2)
    exact hsingle.unique hg_sum
  obtain ⟨hres_sub, hval1⟩ := reg_diff_eq_and_residue_eq_zero_of_real_ray hf_cont hg_cont hray
  refine ⟨sub_eq_zero.mp hres_sub, ?_⟩
  have hsec : A.secondaryConst 0 - A_omit.secondaryConst 0 =
      A.regKernel 1 - A_omit.regKernel 1 := by
    simp [RelPairCorrelationKernel.secondaryConst]
  rw [hsec, hval1]
  have hs1 := eulerFactorPoly_logDeriv_hasSum sIdx (fun u => u.1.relF ι)
    (fun u => π.satake u.1 u.2) hq hf_idx hα_idx (hz_le 1 le_rfl)
  have hz1 : zOf 1 = starRingEnd ℂ (A.probeChar v) / (qNat : ℂ) := by
    dsimp [zOf]
    rw [Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
  dsimp [g, qNat]
  rw [← hs1.tsum_eq, hz1]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : 1 ≤ k
  · simp [hk, relGroupedSatakeTrace_eq_eulerGroupedTrace, sIdx, qNat]
  · simp [hk]

end TruthMines.FunctorialityProbeInjectivity
