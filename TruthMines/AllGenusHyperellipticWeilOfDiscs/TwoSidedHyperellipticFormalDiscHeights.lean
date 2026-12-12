/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import TruthMines.AllGenusHyperellipticWeilOfDiscs.HigherGenusHyperellipticWeilOfDiscsAndNorthcott

/-!
# Constructive Cauchy-Majorant Formal-Disc Existence and All-Genus Two-Sided Arakelov–Weil Formal-Disc Height Equivalence

This module completes the two-sided height theory for Alpöge's hyperelliptic formal-disc interfaces
(`SharpMordellConjecture.lean`, lines 44–65, 144–198, and 638–651):

1. **Cauchy `(n + 1)⁻²` Majorant Series and Constructive All-Genus Formal-Disc Upper Bounds
   (`allGenus_hyperelliptic_formalDivisorHeightLe_linear_upper_bound`,
   `allGenus_hyperelliptic_formalHeightLe_nonempty`)**:
   Bounding the Picard inverse-coordinate series `hypInvXPowerSeries g a = X^2 * hypUnitPowerSeries g a`
   and its unit inverse `hypInvUnitPowerSeries g a ∈ F⟦X⟧` via ultrametric recursion at all finite
   places and quadratic `(n + 1)⁻²` Cauchy-product majorants at all infinite places constructs
   explicit `E = F` global formal-disc witnesses proving that for **every** genus `g ≥ 1`, **every**
   number field `F`, and **every** `a : Fin (2 * g + 1) → F`, there exists an explicit curve
   constant `c₊ : ℝ` such that every `F`-rational affine point `(x₀, y₀)` on
   `y^2 = hyperellipticPoly g a (x)` satisfies
   `FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) (((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c₊)`
   (and in particular `FormalHeightLe g (hyperellipticSubalgebra g a)` is non-vacuously inhabited on
   every odd-degree hyperelliptic curve).
2. **All-Genus Two-Sided Arakelov–Weil Formal-Disc Height Equivalence
   (`allGenus_smooth_hyperelliptic_twoSided_formalDivisorHeight_sandwich`)**:
   Combining the constructive upper bound with `allGenus_smooth_hyperelliptic_weilOfDiscs_numberField`
   proves that on every smooth odd-degree hyperelliptic curve of genus `g ≥ 1` over `F`, the set
   `{h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}` is both
   `Set.Nonempty` and `BddBelow`, with Arakelov infimum `sInf` trapped linearly between
   `(1 / 2) * Height.logHeight₁ x₀ - c₋` and `(([F : ℚ] + 1 / 2) * Height.logHeight₁ x₀ + c₊)`.
-/

set_option autoImplicit false

namespace TruthMines.AllGenusHyperellipticWeilOfDiscs

open scoped BigOperators Classical LaurentSeries Matrix NumberField Polynomial PowerSeries
open Height Module NumberField
open TruthMines.DivisorDiscWeilHyperelliptic

noncomputable section

/-! ## Section 1: Quadratic `(n + 1)⁻²` Cauchy Majorants & Ultrametric Integrality -/

lemma sum_inv_succ_sq_le_two_sub (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) ≤
      2 - 1 / ((k + 1 : ℝ)) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hu : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hstep :
          (1 : ℝ) / (((m + 1 : ℕ) + 1 : ℝ) ^ 2) ≤
            1 / (m + 1 : ℝ) - 1 / ((m + 1 : ℕ) + 1 : ℝ) := by
        have hcast : (((m + 1 : ℕ) + 1 : ℝ)) = (m + 1 : ℝ) + 1 := by push_cast; ring
        rw [hcast, div_sub_div _ _ (ne_of_gt hu) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

lemma sum_inv_succ_sq_le_2 (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) ≤ 2 := by
  cases N with
  | zero => simp
  | succ k =>
      have h := sum_inv_succ_sq_le_two_sub k
      have hpos : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
      linarith

/-- Elementary quadratic convolution majorant:
`∑_{i + j = n} (i + 1)⁻² (j + 1)⁻² ≤ 16 (n + 1)⁻²` for every `n : ℕ`. -/
lemma antidiagonal_inv_succ_sq_le_16 (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2))) ≤
      16 / ((n + 1 : ℝ) ^ 2) := by
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2)) ≤
        (4 / ((n + 1 : ℝ) ^ 2)) *
          ((1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2) + (1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2)) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hhalf : n ≤ 2 * p.1
    · have hle : (n + 1 : ℝ) ≤ 2 * (p.1 + 1 : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * (p.1 + 1) by omega)
      have hdiv : (1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (show (0 : ℝ) ≤ 1 / ((p.2 + 1 : ℝ) ^ 2) by positivity)
      have hextra : (0 : ℝ) ≤ (4 / ((n + 1 : ℝ) ^ 2)) * (1 / ((p.1 + 1 : ℝ) ^ 2)) := by positivity
      linarith
    · have hle : (n + 1 : ℝ) ≤ 2 * (p.2 + 1 : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * (p.2 + 1) by omega)
      have hdiv : (1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 1 / ((p.1 + 1 : ℝ) ^ 2) by positivity)
      have hextra : (0 : ℝ) ≤ (4 / ((n + 1 : ℝ) ^ 2)) * (1 / ((p.2 + 1 : ℝ) ^ 2)) := by positivity
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs1 : (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) ≤ 2 :=
    sum_inv_succ_sq_le_2 (n + 1)
  have hs2 : (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (((n - i : ℕ) + 1 : ℝ) ^ 2)) ≤ 2 := by
    have hrev :
        (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (((n - i : ℕ) + 1 : ℝ) ^ 2)) =
          ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) :=
      Finset.sum_range_reflect (fun i : ℕ => (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) (n + 1)
    rw [hrev]
    exact hs1
  have hfac : (0 : ℝ) ≤ 4 / ((n + 1 : ℝ) ^ 2) := by positivity
  calc
    (4 / ((n + 1 : ℝ) ^ 2)) *
        ((∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) +
          ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (((n - i : ℕ) + 1 : ℝ) ^ 2))
      ≤ (4 / ((n + 1 : ℝ) ^ 2)) * (2 + 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hfac
    _ = 16 / ((n + 1 : ℝ) ^ 2) := by ring

lemma nonarchimedean_finset_sum_le {F ι : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    (s : Finset ι) (f : ι → F) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact (hv _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma abv_finset_sum_le {F ι : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (s : Finset ι) (f : ι → F) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      linarith [v.add_le (f a) (∑ i ∈ t, f i), ih]

/-- Every natural cast and every `ℤ`-integral element of a field `F` has valuation `≤ 1` at every
nonarchimedean absolute value `v` on `F`. -/
lemma nonarchimedean_le_one_of_isIntegral_int {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) :
    (∀ m : ℕ, v (m : F) ≤ 1) ∧
    (∀ z : F, IsIntegral ℤ z → v z ≤ 1) := by
  have hnat : ∀ m : ℕ, v (m : F) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        push_cast
        exact (hv _ _).trans (max_le ih (by rw [v.map_one]))
  have hint : ∀ m : ℤ, v (m : F) ≤ 1 := by
    intro m
    cases m with
    | ofNat k => simpa using hnat k
    | negSucc k =>
        rw [Int.cast_negSucc, v.map_neg]
        exact hnat (k + 1)
  refine ⟨hnat, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hP_mon, hP_ev⟩ := hz
  let d : ℕ := P.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq, ← hd_eq, hP_mon.coeff_natDegree,
      Polynomial.eval₂_C, map_one] at hP_ev
    exact one_ne_zero hP_ev
  have hsplit : z ^ d = -(∑ i ∈ Finset.range d, (P.coeff i : F) * z ^ i) := by
    have hsum := P.as_sum_range_C_mul_X_pow
    change P = ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i at hsum
    rw [Finset.sum_range_succ] at hsum
    have hcd : P.coeff d = 1 := hP_mon.coeff_natDegree
    have hP_aev : Polynomial.aeval z P = 0 := hP_ev
    have hev := congrArg (Polynomial.aeval z) hsum
    rw [hP_aev, map_add, map_sum, hcd] at hev
    have hsum_eq :
        (∑ x ∈ Finset.range d, (Polynomial.aeval z) (Polynomial.C (P.coeff x) * Polynomial.X ^ x)) =
          ∑ i ∈ Finset.range d, (P.coeff i : F) * z ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_intCast]
    have hlast : (Polynomial.aeval z) (Polynomial.C (1 : ℤ) * Polynomial.X ^ d) = z ^ d := by
      rw [Polynomial.C_1, one_mul, map_pow, Polynomial.aeval_X]
    rw [hsum_eq, hlast] at hev
    exact eq_neg_of_add_eq_zero_right hev.symm
  have hv_pos : 0 < v z := lt_trans zero_lt_one hgt
  have hrhs : v (z ^ d) ≤ (v z) ^ (d - 1) := by
    rw [hsplit, v.map_neg]
    refine nonarchimedean_finset_sum_le hv (Finset.range d) _ (by positivity) fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [v.map_mul, map_pow]
    calc
      v (P.coeff i : F) * (v z) ^ i
        ≤ 1 * (v z) ^ (d - 1) :=
          mul_le_mul (hint (P.coeff i))
            (pow_le_pow_right₀ (le_of_lt hgt) (by omega))
            (by positivity) zero_le_one
      _ = (v z) ^ (d - 1) := one_mul _
  rw [map_pow] at hrhs
  have hlt : (v z) ^ (d - 1) < (v z) ^ d :=
    pow_lt_pow_right₀ hgt (by omega)
  linarith

/-! ## Section 2: Power-Series Unit Decomposition and Majorant Bounds on `hypInvUnitPowerSeries` -/

/-- The unit power-series factor `uPS = 1 + ∑_{j < 2g+1} a_j s^{2g+1-j} ∈ F⟦X⟧` satisfying
`hypInvXPowerSeries g a = X^2 * hypUnitPowerSeries g a` and `constantCoeff = 1`. -/
def hypUnitPowerSeries {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) : PowerSeries F :=
  1 + ∑ j : Fin (2 * g + 1),
    PowerSeries.C (a j) * (hypInvXPowerSeries g a) ^ (2 * g + 1 - (j : ℕ))

lemma hypInvXPowerSeries_eq_X_sq_mul_unit {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    hypInvXPowerSeries g a = PowerSeries.X ^ 2 * hypUnitPowerSeries g a :=
  hypInvXPowerSeries_fixedPoint g a

lemma constantCoeff_hypUnitPowerSeries {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    PowerSeries.constantCoeff (hypUnitPowerSeries g a) = 1 := by
  have hs0 : PowerSeries.constantCoeff (hypInvXPowerSeries g a) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hypInvXPowerSeries_eq_X_sq_mul_unit,
      PowerSeries.coeff_X_pow_mul']
    simp
  unfold hypUnitPowerSeries
  rw [map_add, map_one, map_sum]
  have h0 : (∑ j : Fin (2 * g + 1),
      PowerSeries.constantCoeff
        (PowerSeries.C (a j) * (hypInvXPowerSeries g a) ^ (2 * g + 1 - (j : ℕ)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hpos : 2 * g + 1 - (j : ℕ) ≠ 0 := by have := j.2; omega
    rw [map_mul, map_pow, PowerSeries.constantCoeff_C, hs0, zero_pow hpos, mul_zero]
  rw [h0, add_zero]

lemma isUnit_hypUnitPowerSeries {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    IsUnit (hypUnitPowerSeries g a) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_hypUnitPowerSeries]
    exact isUnit_one)

/-- The inverse power series `qPS = (hypUnitPowerSeries g a)⁻¹ ∈ F⟦X⟧`. -/
def hypInvUnitPowerSeries {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) : PowerSeries F :=
  ↑((isUnit_hypUnitPowerSeries g a).unit⁻¹)

lemma hypUnitPowerSeries_mul_inv {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    hypUnitPowerSeries g a * hypInvUnitPowerSeries g a = 1 :=
  IsUnit.mul_val_inv (isUnit_hypUnitPowerSeries g a)

lemma constantCoeff_hypInvUnitPowerSeries {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    PowerSeries.constantCoeff (hypInvUnitPowerSeries g a) = 1 := by
  have h := congrArg (PowerSeries.constantCoeff (R := F)) (hypUnitPowerSeries_mul_inv g a)
  rw [map_mul, constantCoeff_hypUnitPowerSeries, one_mul, map_one] at h
  exact h

lemma coeff_hypUnitPowerSeries_pos {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (hypUnitPowerSeries g a) =
      ∑ j : Fin (2 * g + 1),
        if 2 * (2 * g + 1 - (j : ℕ)) ≤ n then
          a j * PowerSeries.coeff (n - 2 * (2 * g + 1 - (j : ℕ)))
            ((hypUnitPowerSeries g a) ^ (2 * g + 1 - (j : ℕ)))
        else 0 := by
  conv_lhs => unfold hypUnitPowerSeries
  have hn0 : n ≠ 0 := by omega
  rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => False.elim (hn0 h),
    zero_add, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let d : ℕ := 2 * g + 1 - (j : ℕ)
  rw [PowerSeries.coeff_C_mul, hypInvXPowerSeries_eq_X_sq_mul_unit, mul_pow,
    ← pow_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rfl
  · rw [mul_zero]

lemma coeff_hypInvUnitPowerSeries_pos {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (hypInvUnitPowerSeries g a) =
      -(∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff p.1 (hypUnitPowerSeries g a) *
            PowerSeries.coeff p.2 (hypInvUnitPowerSeries g a)) := by
  have hmul := congrArg (PowerSeries.coeff n) (hypUnitPowerSeries_mul_inv g a)
  have hn0 : n ≠ 0 := by omega
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h => False.elim (hn0 h)] at hmul
  have hmem : ((0, n) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
  rw [← Finset.add_sum_erase _ _ hmem] at hmul
  have h0 : PowerSeries.coeff 0 (hypUnitPowerSeries g a) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hypUnitPowerSeries]
  dsimp only at hmul
  rw [h0, one_mul] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

/-- Nonarchimedean power-series product/power preservation on `[0, N]`. -/
lemma nonarchimedean_powerSeries_pow_bound {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (U : PowerSeries F) (N : ℕ)
    (hU : ∀ m ≤ N, v (PowerSeries.coeff m U) * r ^ m ≤ 1) :
    ∀ (d : ℕ) (m : ℕ), m ≤ N → v (PowerSeries.coeff m (U ^ d)) * r ^ m ≤ 1 := by
  intro d
  induction d with
  | zero =>
      intro m _
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with hm0
      · subst hm0; simp
      · simp
  | succ k ih =>
      intro m hm
      rw [pow_succ, PowerSeries.coeff_mul]
      have hdiv : v (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff p.1 (U ^ k) * PowerSeries.coeff p.2 U) ≤ 1 / (r ^ m) := by
        refine nonarchimedean_finset_sum_le hv _ _ (by positivity) fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have h1 := ih p.1 (by omega)
        have h2 := hU p.2 (by omega)
        rw [le_div_iff₀ (pow_pos hr m), v.map_mul, ← hp, pow_add]
        calc
          (v (PowerSeries.coeff p.1 (U ^ k)) * v (PowerSeries.coeff p.2 U)) *
              (r ^ p.1 * r ^ p.2)
            = (v (PowerSeries.coeff p.1 (U ^ k)) * r ^ p.1) *
                (v (PowerSeries.coeff p.2 U) * r ^ p.2) := by ring
          _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      rwa [le_div_iff₀ (pow_pos hr m)] at hdiv

/-- **Ultrametric Coefficient Bound on `hypInvUnitPowerSeries g a` Powers**:
Whenever `v` is nonarchimedean, `0 < r`, and `v (a j) * r ^ (2 * (2g + 1 - j)) ≤ 1` for every `j`,
every power `(hypInvUnitPowerSeries g a) ^ d` satisfies
`v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1` for all `n, d : ℕ`. -/
lemma hypInvUnitPowerSeries_nonarchimedean_bound {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    {g : ℕ} (a : Fin (2 * g + 1) → F) {r : ℝ} (hr : 0 < r)
    (ha : ∀ j : Fin (2 * g + 1), v (a j) * r ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1) :
    ∀ (d n : ℕ),
      v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1 := by
  let uPS := hypUnitPowerSeries g a
  let qPS := hypInvUnitPowerSeries g a
  have hu_all : ∀ n : ℕ, v (PowerSeries.coeff n uPS) * r ^ n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero =>
            dsimp [uPS]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hypUnitPowerSeries,
              v.map_one, pow_zero, mul_one]
        | succ k =>
            have hn_pos : 1 ≤ k + 1 := by omega
            dsimp [uPS]
            rw [coeff_hypUnitPowerSeries_pos g a hn_pos, ← le_div_iff₀ (pow_pos hr (k + 1))]
            refine nonarchimedean_finset_sum_le hv _ _ (by positivity) fun j _ => ?_
            split_ifs with hle
            · let dj : ℕ := 2 * g + 1 - (j : ℕ)
              have hdj_pos : 1 ≤ dj := by have := j.2; omega
              have hm_lt : k + 1 - 2 * dj < k + 1 := by omega
              have hpow := nonarchimedean_powerSeries_pow_bound hv hr uPS (k + 1 - 2 * dj)
                (fun m hm => ih m (lt_of_le_of_lt hm hm_lt)) dj (k + 1 - 2 * dj) le_rfl
              rw [le_div_iff₀ (pow_pos hr (k + 1)), v.map_mul]
              have hsplit_r : r ^ (k + 1) = r ^ (2 * dj) * r ^ (k + 1 - 2 * dj) := by
                rw [← pow_add]; congr 1; omega
              rw [hsplit_r]
              calc
                (v (a j) * v (PowerSeries.coeff (k + 1 - 2 * dj) (uPS ^ dj))) *
                    (r ^ (2 * dj) * r ^ (k + 1 - 2 * dj))
                  = (v (a j) * r ^ (2 * dj)) *
                      (v (PowerSeries.coeff (k + 1 - 2 * dj) (uPS ^ dj)) *
                        r ^ (k + 1 - 2 * dj)) := by ring
                _ ≤ 1 * 1 := mul_le_mul (ha j) hpow (by positivity) zero_le_one
                _ = 1 := one_mul 1
            · rw [v.map_zero]; positivity
  have hq_all : ∀ n : ℕ, v (PowerSeries.coeff n qPS) * r ^ n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero =>
            dsimp [qPS]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hypInvUnitPowerSeries,
              v.map_one, pow_zero, mul_one]
        | succ k =>
            dsimp [qPS]
            rw [coeff_hypInvUnitPowerSeries_pos g a (by omega), v.map_neg,
              ← le_div_iff₀ (pow_pos hr (k + 1))]
            refine nonarchimedean_finset_sum_le hv _ _ (by positivity) fun p hp => ?_
            have hp_erase := Finset.mem_erase.mp hp
            have hp_anti := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_erase.2
            have hp2_lt : p.2 < k + 1 := by
              by_contra hge
              have hp2_eq : p.2 = k + 1 := by omega
              have hp1_eq : p.1 = 0 := by omega
              exact hp_erase.1 (Prod.ext hp1_eq hp2_eq)
            rw [le_div_iff₀ (pow_pos hr (k + 1)), v.map_mul, ← hp_anti, pow_add]
            calc
              (v (PowerSeries.coeff p.1 uPS) * v (PowerSeries.coeff p.2 qPS)) *
                  (r ^ p.1 * r ^ p.2)
                = (v (PowerSeries.coeff p.1 uPS) * r ^ p.1) *
                    (v (PowerSeries.coeff p.2 qPS) * r ^ p.2) := by ring
              _ ≤ 1 * 1 := mul_le_mul (hu_all p.1) (ih p.2 hp2_lt) (by positivity) zero_le_one
              _ = 1 := one_mul 1
  intro d n
  exact nonarchimedean_powerSeries_pow_bound hv hr qPS n (fun m _ => hq_all m) d n le_rfl

/-- Archimedean `(m + 1)⁻²` Cauchy-product preservation on `[0, N]`. -/
lemma archimedean_powerSeries_mul_bound {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {ρ α β : ℝ} (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (A B : PowerSeries F) (N : ℕ)
    (hA : ∀ m ≤ N, v (PowerSeries.coeff m A) * ρ ^ m ≤ α / ((m + 1 : ℝ) ^ 2))
    (hB : ∀ m ≤ N, v (PowerSeries.coeff m B) * ρ ^ m ≤ β / ((m + 1 : ℝ) ^ 2)) :
    ∀ m ≤ N, v (PowerSeries.coeff m (A * B)) * ρ ^ m ≤ (16 * α * β) / ((m + 1 : ℝ) ^ 2) := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  calc
    v (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) * ρ ^ m
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          v (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B)) * ρ ^ m :=
        mul_le_mul_of_nonneg_right (abv_finset_sum_le v _ _) (pow_nonneg hρ m)
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (v (PowerSeries.coeff p.1 A) * ρ ^ p.1) *
            (v (PowerSeries.coeff p.2 B) * ρ ^ p.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [v.map_mul, ← hp, pow_add]
        ring
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (α / ((p.1 + 1 : ℝ) ^ 2)) * (β / ((p.2 + 1 : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact mul_le_mul (hA p.1 (by omega)) (hB p.2 (by omega))
          (mul_nonneg (v.nonneg _) (pow_nonneg hρ _))
          (div_nonneg hα (by positivity))
    _ = (α * β) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (α * β) * (16 / ((m + 1 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (antidiagonal_inv_succ_sq_le_16 m) (mul_nonneg hα hβ)
    _ = (16 * α * β) / ((m + 1 : ℝ) ^ 2) := by ring

lemma archimedean_powerSeries_pow_succ_bound {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U : PowerSeries F) (N : ℕ)
    (hU : ∀ m ≤ N, v (PowerSeries.coeff m U) * ρ ^ m ≤ 1 / ((m + 1 : ℝ) ^ 2)) :
    ∀ (t m : ℕ), m ≤ N →
      v (PowerSeries.coeff m (U ^ (t + 1))) * ρ ^ m ≤ ((16 : ℝ) ^ t) / ((m + 1 : ℝ) ^ 2) := by
  intro t
  induction t with
  | zero =>
      intro m hm
      simpa using hU m hm
  | succ k ih =>
      intro m hm
      rw [pow_succ U (k + 1)]
      refine (archimedean_powerSeries_mul_bound v hρ (by positivity) zero_le_one
        (U ^ (k + 1)) U N ih hU m hm).trans (le_of_eq ?_)
      rw [pow_succ]; ring

/-- **Archimedean Cauchy-Majorant Coefficient Bound on `hypInvUnitPowerSeries g a` Powers**:
For every field `F` with absolute value `v`, genus `g ≥ 1`, coefficients `a : Fin (2g + 1) → F`,
and scaling radius `r > 0`, letting `ρ = 16^(2g) * r`, whenever
`v (a j) * ρ ^ (2 * (2g + 1 - j)) ≤ 1 / (32 * (2g + 1) * (4g + 3)^2 * 16^(2g))` for every `j`,
every power `(hypInvUnitPowerSeries g a) ^ d` (`d ≤ 2g`) satisfies:
* `v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1` for all `n : ℕ`, and
* `v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1 / 2` for all `n ≥ 2g`. -/
lemma hypInvUnitPowerSeries_archimedean_bound {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ j : Fin (2 * g + 1),
      v (a j) * ((16 : ℝ) ^ (2 * g) * r) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤
        1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
          ((16 : ℝ) ^ (2 * g)))) :
    ∀ {d : ℕ}, d ≤ 2 * g →
      (∀ n : ℕ, v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1) ∧
      (∀ n : ℕ, 2 * g ≤ n →
        v (PowerSeries.coeff n ((hypInvUnitPowerSeries g a) ^ d)) * r ^ n ≤ 1 / 2) := by
  let ρ : ℝ := (16 : ℝ) ^ (2 * g) * r
  have hρ : 0 ≤ ρ := by positivity
  let uPS := hypUnitPowerSeries g a
  let qPS := hypInvUnitPowerSeries g a
  have hu_all : ∀ n : ℕ,
      v (PowerSeries.coeff n uPS) * ρ ^ n ≤
        (if n = 0 then (1 : ℝ) else 1 / 32) / ((n + 1 : ℝ) ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero =>
            dsimp [uPS]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hypUnitPowerSeries,
              v.map_one, pow_zero, mul_one]
            norm_num
        | succ k =>
            have hn_pos : 1 ≤ k + 1 := by omega
            have hih_le1 : ∀ m ≤ k,
                v (PowerSeries.coeff m uPS) * ρ ^ m ≤ 1 / ((m + 1 : ℝ) ^ 2) := by
              intro m hm
              have h1 := ih m (by omega)
              refine h1.trans ?_
              split_ifs <;>
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
            rw [ite_eq_right_iff.mpr fun h => False.elim ((show k + 1 ≠ 0 by omega) h)]
            dsimp [uPS]
            rw [coeff_hypUnitPowerSeries_pos g a hn_pos]
            calc
              v (∑ j : Fin (2 * g + 1),
                  if 2 * (2 * g + 1 - (j : ℕ)) ≤ k + 1 then
                    a j * PowerSeries.coeff (k + 1 - 2 * (2 * g + 1 - (j : ℕ)))
                      (uPS ^ (2 * g + 1 - (j : ℕ)))
                  else 0) * ρ ^ (k + 1)
                ≤ (∑ j : Fin (2 * g + 1),
                    v (if 2 * (2 * g + 1 - (j : ℕ)) ≤ k + 1 then
                      a j * PowerSeries.coeff (k + 1 - 2 * (2 * g + 1 - (j : ℕ)))
                        (uPS ^ (2 * g + 1 - (j : ℕ)))
                    else 0)) * ρ ^ (k + 1) :=
                  mul_le_mul_of_nonneg_right (abv_finset_sum_le v _ _) (pow_nonneg hρ _)
              _ = ∑ j : Fin (2 * g + 1),
                    v (if 2 * (2 * g + 1 - (j : ℕ)) ≤ k + 1 then
                      a j * PowerSeries.coeff (k + 1 - 2 * (2 * g + 1 - (j : ℕ)))
                        (uPS ^ (2 * g + 1 - (j : ℕ)))
                    else 0) * ρ ^ (k + 1) := Finset.sum_mul _ _ _
              _ ≤ ∑ _j : Fin (2 * g + 1),
                    ((1 / (32 * ((2 * g + 1 : ℕ) : ℝ))) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  split_ifs with hle
                  · let dj : ℕ := 2 * g + 1 - (j : ℕ)
                    have hdj_pos : 1 ≤ dj := by have := j.2; omega
                    have hdj_le : dj ≤ 2 * g + 1 := by omega
                    let m : ℕ := k + 1 - 2 * dj
                    have hm_le_k : m ≤ k := by omega
                    have hpow := archimedean_powerSeries_pow_succ_bound v hρ uPS k hih_le1
                      (dj - 1) m hm_le_k
                    have hdj_eq : dj - 1 + 1 = dj := by omega
                    rw [hdj_eq] at hpow
                    have h16_le : (16 : ℝ) ^ (dj - 1) ≤ (16 : ℝ) ^ (2 * g) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
                    have hpow' : v (PowerSeries.coeff m (uPS ^ dj)) * ρ ^ m ≤
                        ((16 : ℝ) ^ (2 * g)) / ((m + 1 : ℝ) ^ 2) :=
                      hpow.trans (div_le_div_of_nonneg_right h16_le (by positivity))
                    have hshift_sq :
                        (1 : ℝ) / ((m + 1 : ℝ) ^ 2) ≤
                          (((4 * g + 3 : ℕ) : ℝ) ^ 2) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by
                      have hnat_le : (k + 1) + 1 ≤ (4 * g + 3) * (m + 1) := by
                        calc
                          (k + 1) + 1 = (m + 1) + 2 * dj := by omega
                          _ ≤ (m + 1) + (4 * g + 2) := by omega
                          _ ≤ (m + 1) + (4 * g + 2) * (m + 1) :=
                            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)) _
                          _ = (4 * g + 3) * (m + 1) := by ring
                      have hreal_le : (((k + 1 : ℕ) + 1 : ℝ)) ≤
                          ((4 * g + 3 : ℕ) : ℝ) * (m + 1 : ℝ) := by exact_mod_cast hnat_le
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]
                      nlinarith
                    have hsplit_ρ : ρ ^ (k + 1) = ρ ^ (2 * dj) * ρ ^ m := by
                      rw [← pow_add]; congr 1; omega
                    rw [v.map_mul, hsplit_ρ]
                    calc
                      (v (a j) * v (PowerSeries.coeff m (uPS ^ dj))) * (ρ ^ (2 * dj) * ρ ^ m)
                        = (v (a j) * ρ ^ (2 * dj)) * (v (PowerSeries.coeff m (uPS ^ dj)) * ρ ^ m) := by
                          ring
                      _ ≤ (1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
                            ((16 : ℝ) ^ (2 * g)))) *
                          (((16 : ℝ) ^ (2 * g)) * (1 / ((m + 1 : ℝ) ^ 2))) := by
                          have hp_eq : ((16 : ℝ) ^ (2 * g)) / ((m + 1 : ℝ) ^ 2) =
                              ((16 : ℝ) ^ (2 * g)) * (1 / ((m + 1 : ℝ) ^ 2)) := by ring
                          rw [← hp_eq]
                          exact mul_le_mul (ha j) hpow'
                            (mul_nonneg (v.nonneg _) (pow_nonneg hρ _)) (by positivity)
                      _ ≤ (1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
                            ((16 : ℝ) ^ (2 * g)))) *
                          (((16 : ℝ) ^ (2 * g)) *
                            ((((4 * g + 3 : ℕ) : ℝ) ^ 2) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2))) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_left hshift_sq (by positivity)) (by positivity)
                      _ = (1 / (32 * ((2 * g + 1 : ℕ) : ℝ))) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by
                          have hne1 : ((4 * g + 3 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hne2 : (16 : ℝ) ^ (2 * g) ≠ 0 := by positivity
                          have hne3 : ((2 * g + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                          field_simp [hne1, hne2, hne3]
                  · rw [v.map_zero, zero_mul]; positivity
              _ = (1 / 32) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  have hne : ((2 * g + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  field_simp [hne]
  have hq_all : ∀ n : ℕ, v (PowerSeries.coeff n qPS) * ρ ^ n ≤ 1 / ((n + 1 : ℝ) ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero =>
            dsimp [qPS]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_hypInvUnitPowerSeries,
              v.map_one, pow_zero, mul_one]
            norm_num
        | succ k =>
            dsimp [qPS]
            rw [coeff_hypInvUnitPowerSeries_pos g a (by omega), v.map_neg]
            calc
              v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 1)).erase (0, k + 1),
                  PowerSeries.coeff p.1 uPS * PowerSeries.coeff p.2 qPS) * ρ ^ (k + 1)
                ≤ (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 1)).erase (0, k + 1),
                    v (PowerSeries.coeff p.1 uPS * PowerSeries.coeff p.2 qPS)) * ρ ^ (k + 1) :=
                  mul_le_mul_of_nonneg_right (abv_finset_sum_le v _ _) (pow_nonneg hρ _)
              _ = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 1)).erase (0, k + 1),
                    (v (PowerSeries.coeff p.1 uPS) * ρ ^ p.1) *
                      (v (PowerSeries.coeff p.2 qPS) * ρ ^ p.2) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun p hp => ?_
                  have hp_anti := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
                  rw [v.map_mul, ← hp_anti, pow_add]; ring
              _ ≤ ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 1)).erase (0, k + 1),
                    ((1 / 32 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * (1 / ((p.2 + 1 : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hp_erase := Finset.mem_erase.mp hp
                  have hp_anti := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_erase.2
                  have hp1_ne : p.1 ≠ 0 := by
                    intro h0
                    have hp2_eq : p.2 = k + 1 := by omega
                    exact hp_erase.1 (Prod.ext h0 hp2_eq)
                  have hp2_lt : p.2 < k + 1 := by omega
                  have hu_p1 := hu_all p.1
                  rw [ite_eq_right_iff.mpr fun h => False.elim (hp1_ne h)] at hu_p1
                  exact mul_le_mul hu_p1 (ih p.2 hp2_lt)
                    (mul_nonneg (v.nonneg _) (pow_nonneg hρ _)) (by positivity)
              _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
                    ((1 / 32 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * (1 / ((p.2 + 1 : ℝ) ^ 2)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun _ _ _ => by positivity)
              _ = (1 / 32 : ℝ) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
                    ((1 : ℝ) / ((p.1 + 1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p.2 + 1 : ℝ) ^ 2)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ (1 / 32 : ℝ) * (16 / (((k + 1 : ℕ) + 1 : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (antidiagonal_inv_succ_sq_le_16 (k + 1)) (by norm_num)
              _ ≤ 1 / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by
                  have hden : (0 : ℝ) < (((k + 1 : ℕ) + 1 : ℝ) ^ 2) := by positivity
                  rw [mul_div_assoc', div_le_div_iff₀ hden hden]
                  nlinarith
  intro d hd
  cases d with
  | zero =>
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · rw [pow_zero, PowerSeries.coeff_one]
        split_ifs with hn0
        · subst hn0; simp
        · simp
      · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => False.elim ((show n ≠ 0 by omega) h), v.map_zero, zero_mul]
        norm_num
  | succ t =>
      have ht_le : t < 2 * g := by omega
      have hpow_ρ : ∀ n : ℕ,
          v (PowerSeries.coeff n (qPS ^ (t + 1))) * ρ ^ n ≤ (16 : ℝ) ^ (2 * g) := by
        intro n
        have hp := archimedean_powerSeries_pow_succ_bound v hρ qPS n (fun m _ => hq_all m) t n le_rfl
        have h1 : ((16 : ℝ) ^ t) / ((n + 1 : ℝ) ^ 2) ≤ (16 : ℝ) ^ t := by
          have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (Nat.succ_pos n)
            nlinarith
          exact div_le_self (by positivity) hge1
        exact hp.trans (h1.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
      have hr_from_ρ : ∀ n : ℕ,
          v (PowerSeries.coeff n (qPS ^ (t + 1))) * r ^ n ≤
            ((16 : ℝ) ^ (2 * g)) / (((16 : ℝ) ^ (2 * g)) ^ n) := by
        intro n
        rw [le_div_iff₀ (by positivity)]
        have hrew : (v (PowerSeries.coeff n (qPS ^ (t + 1))) * r ^ n) *
            (((16 : ℝ) ^ (2 * g)) ^ n) =
            v (PowerSeries.coeff n (qPS ^ (t + 1))) * ρ ^ n := by
          dsimp [ρ]; rw [mul_pow]; ring
        rw [hrew]
        exact hpow_ρ n
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · cases n with
        | zero =>
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
              constantCoeff_hypInvUnitPowerSeries, one_pow, v.map_one, pow_zero, mul_one]
        | succ m =>
            refine (hr_from_ρ (m + 1)).trans ?_
            rw [div_le_one (by positivity)]
            simpa using (pow_le_pow_right₀ (a := (16 : ℝ) ^ (2 * g))
              (by exact one_le_pow₀ (by norm_num)) (Nat.succ_pos m))
      · refine (hr_from_ρ n).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn2 : 2 ≤ n := by omega
        have h16_2 : ((16 : ℝ) ^ (2 * g)) ^ 2 ≤ ((16 : ℝ) ^ (2 * g)) ^ n :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn2
        have h16_ge16 : (16 : ℝ) ≤ (16 : ℝ) ^ (2 * g) := by
          have : 1 ≤ 2 * g := by omega
          calc
            (16 : ℝ) = (16 : ℝ) ^ 1 := (pow_one 16).symm
            _ ≤ (16 : ℝ) ^ (2 * g) := pow_le_pow_right₀ (by norm_num) this
        nlinarith

/-! ## Section 3: Local & Global `FormalIsMarkedDisc` Witnesses and Two-Sided Formal-Disc Sandwich -/

lemma laurent_smul_order_and_leadingCoeff {F : Type*} [Field F]
    {c : F} (hc : c ≠ 0) {u : F⸨X⸩} (hu : u ≠ 0) :
    (c • u).order = u.order ∧ (c • u).leadingCoeff = c * u.leadingCoeff := by
  have huc : u.coeff u.order ≠ 0 := fun h0 => hu (HahnSeries.coeff_order_eq_zero.mp h0)
  have hsc : (c • u).coeff u.order ≠ 0 := by
    rw [HahnSeries.coeff_smul, smul_eq_mul]; exact mul_ne_zero hc huc
  have hs_ne : c • u ≠ 0 := fun h0 => hsc (by rw [h0]; rfl)
  have hord : (c • u).order = u.order := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero hsc
    · by_contra hlt; push Not at hlt
      have h0 : u.coeff (c • u).order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
      refine hs_ne (HahnSeries.coeff_order_eq_zero.mp ?_)
      rw [HahnSeries.coeff_smul, smul_eq_mul, h0, mul_zero]
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord, HahnSeries.coeff_smul, smul_eq_mul,
    ← HahnSeries.leadingCoeff_eq]

lemma hypUniformizer_inv_pow_eq_single {F : Type*} [Field F] (k : ℕ) :
    ((hypUniformizer F)⁻¹) ^ k = HahnSeries.single (-(k : ℤ)) (1 : F) := by
  have hinv : (hypUniformizer F)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : F) := by
    have ht_ne : hypUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    refine mul_left_cancel₀ ht_ne ?_
    rw [mul_inv_cancel₀ ht_ne]
    unfold hypUniformizer
    rw [HahnSeries.single_mul_single, one_mul]
    simp [HahnSeries.single_zero_one]
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
      rw [pow_succ, ih, hinv, HahnSeries.single_mul_single, one_mul]
      apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F))
      omega

lemma hyperellipticX_eq_single_mul_invUnit {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) :
    hyperellipticX g a =
      HahnSeries.single (-2 : ℤ) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F (hypInvUnitPowerSeries g a) := by
  obtain ⟨hs_ne, _, _⟩ := hypInvX_order_and_leadingCoeff (F := F) g a
  have ht_ne : hypUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hs_eq : hypInvX g a =
      (hypUniformizer F) ^ 2 * HahnSeries.ofPowerSeries ℤ F (hypUnitPowerSeries g a) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ F) (hypInvXPowerSeries_eq_X_sq_mul_unit g a)
    rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X] at h
    exact h
  have huq :
      HahnSeries.ofPowerSeries ℤ F (hypUnitPowerSeries g a) *
        HahnSeries.ofPowerSeries ℤ F (hypInvUnitPowerSeries g a) = 1 := by
    rw [← map_mul, hypUnitPowerSeries_mul_inv, map_one]
  refine mul_left_cancel₀ hs_ne ?_
  rw [show hyperellipticX g a = (hypInvX g a)⁻¹ from rfl, mul_inv_cancel₀ hs_ne]
  have hsingle : HahnSeries.single (-2 : ℤ) (1 : F) = ((hypUniformizer F)⁻¹) ^ 2 := by
    simpa using (hypUniformizer_inv_pow_eq_single (F := F) 2).symm
  rw [hs_eq, hsingle]
  symm
  calc
    (hypUniformizer F ^ 2 * HahnSeries.ofPowerSeries ℤ F (hypUnitPowerSeries g a)) *
        ((hypUniformizer F)⁻¹ ^ 2 * HahnSeries.ofPowerSeries ℤ F (hypInvUnitPowerSeries g a))
      = (hypUniformizer F * (hypUniformizer F)⁻¹) ^ 2 *
          (HahnSeries.ofPowerSeries ℤ F (hypUnitPowerSeries g a) *
            HahnSeries.ofPowerSeries ℤ F (hypInvUnitPowerSeries g a)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ ht_ne, huq, one_pow, mul_one]

lemma hyperelliptic_polarMonomial_eq {F : Type*} [Field F] (g : ℕ)
    (a : Fin (2 * g + 1) → F) {k : ℕ} (hk : 2 * g ≤ k) :
    (if Even k then
      (hyperellipticX g a) ^ (k / 2)
    else
      (hyperellipticX g a) ^ ((k - (2 * g + 1)) / 2) * hyperellipticY g a) =
      HahnSeries.single (-(k : ℤ)) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) := by
  have hx_eq : hyperellipticX g a =
      ((hypUniformizer F)⁻¹) ^ 2 * HahnSeries.ofPowerSeries ℤ F (hypInvUnitPowerSeries g a) := by
    rw [hyperellipticX_eq_single_mul_invUnit, hypUniformizer_inv_pow_eq_single]
    norm_num
  have hy_eq : hyperellipticY g a =
      ((hypUniformizer F)⁻¹) ^ (2 * g + 1) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g) := by
    change (hypUniformizer F)⁻¹ * (hyperellipticX g a) ^ g = _
    rw [hx_eq, mul_pow, ← pow_mul, ← map_pow]
    calc
      (hypUniformizer F)⁻¹ * (((hypUniformizer F)⁻¹) ^ (2 * g) *
          HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g))
        = ((hypUniformizer F)⁻¹ ^ 1 * ((hypUniformizer F)⁻¹) ^ (2 * g)) *
            HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g) := by
          rw [pow_one]; ring
      _ = ((hypUniformizer F)⁻¹) ^ (2 * g + 1) *
            HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g) := by
          rw [← pow_add]; congr 2; omega
  split_ifs with hev
  · rcases hev with ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    rw [hm, hx_eq, mul_pow, ← pow_mul, ← map_pow, show 2 * m = m + m by omega,
      hypUniformizer_inv_pow_eq_single]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨m, rfl⟩
    have hm_ge : g ≤ m := by omega
    have hr : (2 * m + 1 - (2 * g + 1)) / 2 = m - g := by omega
    have hk2 : (2 * m + 1) / 2 = m := by omega
    rw [hr, hk2, hx_eq, hy_eq, mul_pow, ← pow_mul, ← map_pow]
    calc
      (((hypUniformizer F)⁻¹) ^ (2 * (m - g)) *
          HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (m - g))) *
        (((hypUniformizer F)⁻¹) ^ (2 * g + 1) *
          HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g))
        = (((hypUniformizer F)⁻¹) ^ (2 * (m - g)) * ((hypUniformizer F)⁻¹) ^ (2 * g + 1)) *
            (HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (m - g)) *
              HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ g)) := by ring
      _ = ((hypUniformizer F)⁻¹) ^ (2 * m + 1) *
            HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ m) := by
            have he1 : 2 * (m - g) + (2 * g + 1) = 2 * m + 1 := by omega
            have he2 : m - g + g = m := by omega
            rw [← pow_add, he1, ← map_mul, ← pow_add, he2]
      _ = HahnSeries.single (-((2 * m + 1 : ℕ) : ℤ)) (1 : F) *
            HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ m) := by
            rw [hypUniformizer_inv_pow_eq_single]

/-- Centered witness in `hyperellipticSubalgebra g a` of exact pole order `-k` (`2g ≤ k ≤ 4g`),
leading coefficient `1`, and vanishing point evaluation `φ(u_k) = 0` at `(x₀, y₀)`. -/
lemma exists_centered_hyperelliptic_marked_witness {F : Type*} [Field F]
    {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
    {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ (u : hyperellipticSubalgebra g a) (c₀ : F),
      hyperellipticPointAlgHom hpt u = 0 ∧
      u.1.order = -(k : ℤ) ∧
      u.1.leadingCoeff = 1 ∧
      u.1 = HahnSeries.single (-(k : ℤ)) (1 : F) *
          HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) -
        HahnSeries.single 0 c₀ ∧
      c₀ = (if Even k then x₀ ^ (k / 2) else x₀ ^ ((k - (2 * g + 1)) / 2) * y₀) := by
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  let φ := hyperellipticPointAlgHom hpt
  have hφ_x : φ xA = x₀ := hyperellipticPointAlgHom_apply_X hpt
  have hφ_y : φ yA = y₀ := hyperellipticPointAlgHom_apply_Y hpt
  let c₀ : F := if Even k then x₀ ^ (k / 2) else x₀ ^ ((k - (2 * g + 1)) / 2) * y₀
  let u_pol : hyperellipticSubalgebra g a :=
    if Even k then xA ^ (k / 2) else xA ^ ((k - (2 * g + 1)) / 2) * yA
  let u : hyperellipticSubalgebra g a := u_pol - algebraMap F (hyperellipticSubalgebra g a) c₀
  have hφ_u : φ u = 0 := by
    dsimp [u, u_pol, c₀]
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
    split_ifs <;> simp [hφ_x, hφ_y]
  have halg_single : ∀ r : F,
      (algebraMap F (hyperellipticSubalgebra g a) r).1 = HahnSeries.single 0 r := by
    intro r
    change algebraMap F F⸨X⸩ r = HahnSeries.single 0 r
    ext z
    rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hpol_val : u_pol.1 =
      HahnSeries.single (-(k : ℤ)) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) := by
    rw [← hyperelliptic_polarMonomial_eq g a hk.1]
    dsimp [u_pol, xA, yA]
    split_ifs <;> rfl
  have hu_val : u.1 =
      HahnSeries.single (-(k : ℤ)) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) -
        HahnSeries.single 0 c₀ := by
    change u_pol.1 - (algebraMap F (hyperellipticSubalgebra g a) c₀).1 = _
    rw [hpol_val, halg_single]
  -- Compute `u.1.order = -k` and `u.1.leadingCoeff = 1` directly from coefficients:
  let Q : PowerSeries F := (hypInvUnitPowerSeries g a) ^ (k / 2)
  have hQ0 : PowerSeries.coeff 0 Q = 1 := by
    dsimp [Q]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_hypInvUnitPowerSeries, one_pow]
  have hk_pos : 1 ≤ k := by have := hk.1; omega
  have hcoeff_lt : ∀ z < -(k : ℤ), u.1.coeff z = 0 := by
    intro z hz
    rw [hu_val, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨m, hm⟩ => by
      change (m : ℤ) = z - -(k : ℤ) at hm
      omega
  have hcoeff_eq : u.1.coeff (-(k : ℤ)) = 1 := by
    rw [hu_val, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, sub_self,
      HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    change (HahnSeries.ofPowerSeries ℤ F Q).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff, hQ0]
  have hu_ne : u.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff_eq, h0]; rfl)
  have hord : u.1.order = -(k : ℤ) := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hcoeff_eq ▸ one_ne_zero)
    · by_contra hlt
      push Not at hlt
      exact hu_ne (HahnSeries.coeff_order_eq_zero.mp (hcoeff_lt _ hlt))
  have hlc : u.1.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hord, hcoeff_eq]
  exact ⟨u, c₀, hφ_u, hord, hlc, hu_val, rfl⟩

/-- Local nonarchimedean `FormalIsMarkedDisc` witness at `(x₀, y₀)` via `DivisorDiscWeilHyperelliptic.laurentScaleAlgHom`. -/
lemma local_nonarchimedean_formalIsMarkedDisc {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
    {ν : F} (hν : ν ≠ 0) (_hν_le1 : v ν ≤ 1)
    (ha_ν : ∀ j : Fin (2 * g + 1), v (a j) * (v ν) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1)
    (hx_ν : v x₀ * (v ν) ^ 2 ≤ 1) :
    FormalIsMarkedDisc g ![hyperellipticPointAlgHom hpt] v
      ((DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν).comp (hyperellipticSubalgebra g a).val) ν := by
  have hv_pos : 0 < v ν := v.pos hν
  -- Deduce `v y₀ * (v ν)^(2g + 1) ≤ 1` from `hpt` and ultrametricity:
  have hy_ν : v y₀ * (v ν) ^ (2 * g + 1) ≤ 1 := by
    have hsq : (y₀ * ν ^ (2 * g + 1)) ^ 2 =
        (x₀ * ν ^ 2) ^ (2 * g + 1) +
          ∑ j : Fin (2 * g + 1),
            (a j * ν ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * ν ^ 2) ^ (j : ℕ) := by
      have hmul := congrArg (fun t : F => t * ν ^ (2 * (2 * g + 1))) hpt
      unfold hyperellipticPoly at hmul
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hmul
      calc
        (y₀ * ν ^ (2 * g + 1)) ^ 2
          = y₀ ^ 2 * ν ^ (2 * (2 * g + 1)) := by rw [mul_pow, ← pow_mul, show (2 * g + 1) * 2 = 2 * (2 * g + 1) by omega]
        _ = (x₀ ^ (2 * g + 1) + ∑ j : Fin (2 * g + 1), a j * x₀ ^ (j : ℕ)) *
              ν ^ (2 * (2 * g + 1)) := hmul
        _ = x₀ ^ (2 * g + 1) * (ν ^ 2) ^ (2 * g + 1) +
              ∑ j : Fin (2 * g + 1), (a j * x₀ ^ (j : ℕ)) * ν ^ (2 * (2 * g + 1)) := by
              rw [add_mul, Finset.sum_mul, ← pow_mul]
        _ = (x₀ * ν ^ 2) ^ (2 * g + 1) +
              ∑ j : Fin (2 * g + 1),
                (a j * ν ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * ν ^ 2) ^ (j : ℕ) := by
              rw [mul_pow]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              have hsplit : ν ^ (2 * (2 * g + 1)) =
                  ν ^ (2 * (2 * g + 1 - (j : ℕ))) * (ν ^ 2) ^ (j : ℕ) := by
                rw [← pow_mul, ← pow_add]; congr 1; have := j.2; omega
              rw [hsplit, mul_pow]; ring
    have hv_sq : (v y₀ * (v ν) ^ (2 * g + 1)) ^ 2 ≤ 1 := by
      have h1 : (v y₀ * (v ν) ^ (2 * g + 1)) ^ 2 = v ((y₀ * ν ^ (2 * g + 1)) ^ 2) := by
        rw [map_pow, v.map_mul, map_pow]
      rw [h1, hsq]
      refine (hv _ _).trans (max_le ?_ ?_)
      · rw [map_pow, v.map_mul, map_pow]
        exact pow_le_one₀ (by positivity) hx_ν
      · refine nonarchimedean_finset_sum_le hv _ _ zero_le_one fun j _ => ?_
        rw [v.map_mul, v.map_mul, map_pow, map_pow, v.map_mul, map_pow]
        calc
          (v (a j) * v ν ^ (2 * (2 * g + 1 - (j : ℕ)))) * (v x₀ * v ν ^ 2) ^ (j : ℕ)
            ≤ 1 * 1 := mul_le_mul (ha_ν j) (pow_le_one₀ (by positivity) hx_ν)
                (by positivity) zero_le_one
          _ = 1 := one_mul 1
    by_contra hgt
    push Not at hgt
    nlinarith [show 0 ≤ v y₀ * (v ν) ^ (2 * g + 1) by positivity]
  let ι := (DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν).comp (hyperellipticSubalgebra g a).val
  refine ⟨hν, fun f => ⟨DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hν f.1,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hν f.1⟩, fun k hk => ?_⟩
  obtain ⟨u, c₀, hφ_u, hu_ord, hu_lc, hu_val, hc₀_eq⟩ :=
    exists_centered_hyperelliptic_marked_witness hg a hpt hk
  let c : hyperellipticSubalgebra g a →₀ F := Finsupp.single u (ν ^ k)
  let f : F⸨X⸩ := c.sum fun b e => e • ι b
  have hf_eq : f = (ν ^ k) • ι u := by
    dsimp [f, c]; rw [Finsupp.sum_single_index (by simp)]
  have hιu_ord : (ι u).order = -(k : ℤ) := by
    rw [show ι u = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν u.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hν u.1, hu_ord]
  have hιu_ne : ι u ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hιu_ord
    have : 1 ≤ k := by have := hk.1; omega
    omega
  obtain ⟨hsm_ord, hsm_lc⟩ := laurent_smul_order_and_leadingCoeff (pow_ne_zero k hν) hιu_ne
  have hf_ord : f.order = -(k : ℤ) := by rw [hf_eq, hsm_ord, hιu_ord]
  have hf_lc : f.leadingCoeff = 1 := by
    rw [hf_eq, hsm_lc,
      show ι u = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν u.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hν u.1,
      hu_ord, hu_lc, Algebra.algebraMap_self_apply, mul_one, ← zpow_natCast, ← zpow_add₀ hν]
    simp
  refine ⟨c, f, rfl, hf_ord, hf_lc, ?_, ?_⟩
  · intro z
    rw [hf_eq, HahnSeries.coeff_smul, smul_eq_mul]
    change v (ν ^ k * (ν ^ z * algebraMap F F (u.1.coeff z))) ≤ 1
    rw [Algebra.algebraMap_self_apply]
    by_cases hz_lt : z < -(k : ℤ)
    · have hc0 : u.1.coeff z = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hu_ord])
      simp [hc0]
    · push Not at hz_lt
      let n : ℕ := (z + (k : ℤ)).toNat
      have hn_eq : (n : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
      have hpow_z : ν ^ k * ν ^ z = ν ^ n := by
        rw [← zpow_natCast ν k, ← zpow_add₀ hν, add_comm, ← hn_eq, zpow_natCast]
      rw [← mul_assoc, hpow_z, hu_val, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
      have hsub_eq : z - -(k : ℤ) = (n : ℤ) := by omega
      rw [hsub_eq, HahnSeries.ofPowerSeries_apply_coeff]
      have hQ_bound := hypInvUnitPowerSeries_nonarchimedean_bound hv a hv_pos ha_ν (k / 2) n
      by_cases hz0 : z = 0
      · subst hz0
        have hn_k : n = k := by dsimp [n]; omega
        rw [hn_k] at hQ_bound
        rw [hn_k, HahnSeries.coeff_single_same, mul_sub, sub_eq_add_neg]
        refine (hv _ _).trans (max_le ?_ ?_)
        · rw [v.map_mul, map_pow, mul_comm]; exact hQ_bound
        · rw [v.map_neg, v.map_mul, map_pow, hc₀_eq]
          split_ifs with hev
          · rcases hev with ⟨m, rfl⟩
            have hm : (m + m) / 2 = m := by omega
            have h2m : m + m = 2 * m := by omega
            rw [hm, h2m, v.map_pow]
            calc
              v ν ^ (2 * m) * v x₀ ^ m = (v x₀ * v ν ^ 2) ^ m := by rw [pow_mul]; ring
              _ ≤ 1 := pow_le_one₀ (by positivity) hx_ν
          · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
            rcases hodd with ⟨m, rfl⟩
            have hm_ge : g ≤ m := by have := hk.1; omega
            have hr : (2 * m + 1 - (2 * g + 1)) / 2 = m - g := by omega
            rw [hr, v.map_mul, map_pow]
            have hsplit_v : v ν ^ (2 * m + 1) = (v ν ^ 2) ^ (m - g) * v ν ^ (2 * g + 1) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            rw [hsplit_v]
            calc
              ((v ν ^ 2) ^ (m - g) * v ν ^ (2 * g + 1)) * (v x₀ ^ (m - g) * v y₀)
                = (v x₀ * v ν ^ 2) ^ (m - g) * (v y₀ * v ν ^ (2 * g + 1)) := by ring
              _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) hx_ν) hy_ν
                  (by positivity) zero_le_one
              _ = 1 := one_mul 1
      · rw [HahnSeries.coeff_single_of_ne hz0, sub_zero, v.map_mul, map_pow, mul_comm]
        exact hQ_bound
  · intro i
    fin_cases i
    dsimp [c]
    rw [Finsupp.sum_single_index (by simp)]
    simp [hφ_u]

/-- Local archimedean `FormalIsMarkedDisc` witness at `(x₀, y₀)` via `DivisorDiscWeilHyperelliptic.laurentScaleAlgHom`. -/
lemma local_archimedean_formalIsMarkedDisc {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
    {μ : F} (hμ : μ ≠ 0) (_hμ_le1 : v μ ≤ 1)
    (ha_μ : ∀ j : Fin (2 * g + 1),
      v (a j) * ((16 : ℝ) ^ (2 * g) * v μ) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤
        1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
          ((16 : ℝ) ^ (2 * g))))
    (hx_μ : v x₀ * (v μ) ^ 2 ≤ 1 / (8 * ((2 * g + 2 : ℕ) : ℝ))) :
    FormalIsMarkedDisc g ![hyperellipticPointAlgHom hpt] v
      ((DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ).comp (hyperellipticSubalgebra g a).val) μ := by
  have hv_nn : 0 ≤ v μ := v.nonneg μ
  have hx_half : v x₀ * (v μ) ^ 2 ≤ 1 / 2 :=
    hx_μ.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by exact_mod_cast (show 2 ≤ 8 * (2 * g + 2) by omega)))
  have hx_le1 : v x₀ * (v μ) ^ 2 ≤ 1 := hx_half.trans (by norm_num)
  have ha_small : ∀ j : Fin (2 * g + 1),
      v (a j) * (v μ) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1 / (4 * ((2 * g + 2 : ℕ) : ℝ)) := by
    intro j
    let dj : ℕ := 2 * g + 1 - (j : ℕ)
    have hdj_pos : 1 ≤ dj := by have := j.2; omega
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (2 * g) := one_le_pow₀ (by norm_num)
    have hle_ρ : v (a j) * (v μ) ^ (2 * dj) ≤
        v (a j) * ((16 : ℝ) ^ (2 * g) * v μ) ^ (2 * dj) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_nn ?_ _) (v.nonneg _)
      exact le_mul_of_one_le_left hv_nn h16
    refine hle_ρ.trans ((ha_μ j).trans ?_)
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hge1 : (1 : ℝ) ≤ (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (2 * g)) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * g + 3 by omega))) h16
    have hlin : (4 * ((2 * g + 2 : ℕ) : ℝ)) ≤ 32 * ((2 * g + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * (2 * g + 2) ≤ 32 * (2 * g + 1) by omega)
    nlinarith
  -- Deduce `v y₀ * (v μ)^(2g + 1) ≤ 1 / 2` from `hpt` and triangle inequality:
  have hy_half : v y₀ * (v μ) ^ (2 * g + 1) ≤ 1 / 2 := by
    have hsq : (y₀ * μ ^ (2 * g + 1)) ^ 2 =
        (x₀ * μ ^ 2) ^ (2 * g + 1) +
          ∑ j : Fin (2 * g + 1),
            (a j * μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * μ ^ 2) ^ (j : ℕ) := by
      have hmul := congrArg (fun t : F => t * μ ^ (2 * (2 * g + 1))) hpt
      unfold hyperellipticPoly at hmul
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hmul
      calc
        (y₀ * μ ^ (2 * g + 1)) ^ 2
          = y₀ ^ 2 * μ ^ (2 * (2 * g + 1)) := by rw [mul_pow, ← pow_mul, show (2 * g + 1) * 2 = 2 * (2 * g + 1) by omega]
        _ = (x₀ ^ (2 * g + 1) + ∑ j : Fin (2 * g + 1), a j * x₀ ^ (j : ℕ)) *
              μ ^ (2 * (2 * g + 1)) := hmul
        _ = x₀ ^ (2 * g + 1) * (μ ^ 2) ^ (2 * g + 1) +
              ∑ j : Fin (2 * g + 1), (a j * x₀ ^ (j : ℕ)) * μ ^ (2 * (2 * g + 1)) := by
              rw [add_mul, Finset.sum_mul, ← pow_mul]
        _ = (x₀ * μ ^ 2) ^ (2 * g + 1) +
              ∑ j : Fin (2 * g + 1),
                (a j * μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * μ ^ 2) ^ (j : ℕ) := by
              rw [mul_pow]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              have hsplit : μ ^ (2 * (2 * g + 1)) =
                  μ ^ (2 * (2 * g + 1 - (j : ℕ))) * (μ ^ 2) ^ (j : ℕ) := by
                rw [← pow_mul, ← pow_add]; congr 1; have := j.2; omega
              rw [hsplit, mul_pow]; ring
    have hv_sq : (v y₀ * (v μ) ^ (2 * g + 1)) ^ 2 ≤ 1 / 4 := by
      have h1 : (v y₀ * (v μ) ^ (2 * g + 1)) ^ 2 = v ((y₀ * μ ^ (2 * g + 1)) ^ 2) := by
        rw [map_pow, v.map_mul, map_pow]
      rw [h1, hsq]
      refine (v.add_le _ _).trans ?_
      have ht1 : v ((x₀ * μ ^ 2) ^ (2 * g + 1)) ≤ 1 / (4 * ((2 * g + 2 : ℕ) : ℝ)) := by
        rw [map_pow, v.map_mul, map_pow]
        calc
          (v x₀ * v μ ^ 2) ^ (2 * g + 1)
            = (v x₀ * v μ ^ 2) * (v x₀ * v μ ^ 2) ^ (2 * g) := by rw [pow_succ']
          _ ≤ (1 / (8 * ((2 * g + 2 : ℕ) : ℝ))) * 1 :=
              mul_le_mul hx_μ (pow_le_one₀ (by positivity) hx_le1) (by positivity) (by positivity)
          _ ≤ 1 / (4 * ((2 * g + 2 : ℕ) : ℝ)) := by
              rw [mul_one]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have ht2 : v (∑ j : Fin (2 * g + 1),
          (a j * μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * μ ^ 2) ^ (j : ℕ)) ≤
          ((2 * g + 1 : ℕ) : ℝ) * (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) := by
        refine (abv_finset_sum_le v _ _).trans ?_
        calc
          (∑ j : Fin (2 * g + 1),
              v ((a j * μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * μ ^ 2) ^ (j : ℕ)))
            ≤ ∑ _j : Fin (2 * g + 1), (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [v.map_mul, v.map_mul, map_pow, map_pow, v.map_mul, map_pow]
                calc
                  (v (a j) * v μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (v x₀ * v μ ^ 2) ^ (j : ℕ)
                    ≤ (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) * 1 :=
                      mul_le_mul (ha_small j) (pow_le_one₀ (by positivity) hx_le1)
                        (by positivity) (by positivity)
                  _ = 1 / (4 * ((2 * g + 2 : ℕ) : ℝ)) := mul_one _
          _ = ((2 * g + 1 : ℕ) : ℝ) * (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc
        v ((x₀ * μ ^ 2) ^ (2 * g + 1)) +
            v (∑ j : Fin (2 * g + 1),
              (a j * μ ^ (2 * (2 * g + 1 - (j : ℕ)))) * (x₀ * μ ^ 2) ^ (j : ℕ))
          ≤ (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) +
              ((2 * g + 1 : ℕ) : ℝ) * (1 / (4 * ((2 * g + 2 : ℕ) : ℝ))) := add_le_add ht1 ht2
        _ = 1 / 4 := by
            have hne : ((2 * g + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hcast : ((2 * g + 2 : ℕ) : ℝ) = ((2 * g + 1 : ℕ) : ℝ) + 1 := by
              push_cast; ring
            field_simp [hne]; linarith
    by_contra hgt
    push Not at hgt
    nlinarith [show 0 ≤ v y₀ * (v μ) ^ (2 * g + 1) by positivity]
  let ι := (DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ).comp (hyperellipticSubalgebra g a).val
  refine ⟨hμ, fun f => ⟨DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hμ f.1,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hμ f.1⟩, fun k hk => ?_⟩
  obtain ⟨u, c₀, hφ_u, hu_ord, hu_lc, hu_val, hc₀_eq⟩ :=
    exists_centered_hyperelliptic_marked_witness hg a hpt hk
  let c : hyperellipticSubalgebra g a →₀ F := Finsupp.single u (μ ^ k)
  let f : F⸨X⸩ := c.sum fun b e => e • ι b
  have hf_eq : f = (μ ^ k) • ι u := by
    dsimp [f, c]; rw [Finsupp.sum_single_index (by simp)]
  have hιu_ord : (ι u).order = -(k : ℤ) := by
    rw [show ι u = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ u.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hμ u.1, hu_ord]
  have hιu_ne : ι u ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hιu_ord
    have : 1 ≤ k := by have := hk.1; omega
    omega
  obtain ⟨hsm_ord, hsm_lc⟩ := laurent_smul_order_and_leadingCoeff (pow_ne_zero k hμ) hιu_ne
  have hf_ord : f.order = -(k : ℤ) := by rw [hf_eq, hsm_ord, hιu_ord]
  have hf_lc : f.leadingCoeff = 1 := by
    rw [hf_eq, hsm_lc,
      show ι u = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ u.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hμ u.1,
      hu_ord, hu_lc, Algebra.algebraMap_self_apply, mul_one, ← zpow_natCast, ← zpow_add₀ hμ]
    simp
  have hk2_le : k / 2 ≤ 2 * g := by have := hk.2; omega
  obtain ⟨hQ_le1, hQ_half⟩ := hypInvUnitPowerSeries_archimedean_bound v hg a hv_nn ha_μ hk2_le
  refine ⟨c, f, rfl, hf_ord, hf_lc, ?_, ?_⟩
  · intro z
    rw [hf_eq, HahnSeries.coeff_smul, smul_eq_mul]
    change v (μ ^ k * (μ ^ z * algebraMap F F (u.1.coeff z))) ≤ 1
    rw [Algebra.algebraMap_self_apply]
    by_cases hz_lt : z < -(k : ℤ)
    · have hc0 : u.1.coeff z = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hu_ord])
      simp [hc0]
    · push Not at hz_lt
      let n : ℕ := (z + (k : ℤ)).toNat
      have hn_eq : (n : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
      have hpow_z : μ ^ k * μ ^ z = μ ^ n := by
        rw [← zpow_natCast μ k, ← zpow_add₀ hμ, add_comm, ← hn_eq, zpow_natCast]
      rw [← mul_assoc, hpow_z, hu_val, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
      have hsub_eq : z - -(k : ℤ) = (n : ℤ) := by omega
      rw [hsub_eq, HahnSeries.ofPowerSeries_apply_coeff]
      by_cases hz0 : z = 0
      · subst hz0
        have hn_k : n = k := by dsimp [n]; omega
        rw [hn_k, HahnSeries.coeff_single_same, mul_sub]
        have hp1 : v (μ ^ k * PowerSeries.coeff k ((hypInvUnitPowerSeries g a) ^ (k / 2))) ≤
            1 / 2 := by
          rw [v.map_mul, map_pow, mul_comm]
          exact hQ_half k hk.1
        have hp2 : v (μ ^ k * c₀) ≤ 1 / 2 := by
          rw [v.map_mul, map_pow, hc₀_eq]
          split_ifs with hev
          · rcases hev with ⟨m, rfl⟩
            have hm : (m + m) / 2 = m := by omega
            have hm_pos : 1 ≤ m := by have := hk.1; omega
            have h2m : m + m = 2 * m := by omega
            rw [hm, h2m, v.map_pow]
            calc
              v μ ^ (2 * m) * v x₀ ^ m
                = (v x₀ * v μ ^ 2) ^ m := by rw [pow_mul]; ring
              _ = (v x₀ * v μ ^ 2) * (v x₀ * v μ ^ 2) ^ (m - 1) := by
                  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              _ ≤ (1 / 2) * 1 := mul_le_mul hx_half (pow_le_one₀ (by positivity) hx_le1)
                  (by positivity) (by norm_num)
              _ = 1 / 2 := mul_one _
          · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
            rcases hodd with ⟨m, rfl⟩
            have hm_ge : g ≤ m := by have := hk.1; omega
            have hr : (2 * m + 1 - (2 * g + 1)) / 2 = m - g := by omega
            rw [hr, v.map_mul, map_pow]
            have hsplit_v : v μ ^ (2 * m + 1) = (v μ ^ 2) ^ (m - g) * v μ ^ (2 * g + 1) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            rw [hsplit_v]
            calc
              ((v μ ^ 2) ^ (m - g) * v μ ^ (2 * g + 1)) * (v x₀ ^ (m - g) * v y₀)
                = (v x₀ * v μ ^ 2) ^ (m - g) * (v y₀ * v μ ^ (2 * g + 1)) := by ring
              _ ≤ 1 * (1 / 2) := mul_le_mul (pow_le_one₀ (by positivity) hx_le1) hy_half
                  (by positivity) zero_le_one
              _ = 1 / 2 := one_mul _
        calc
          v (μ ^ k * PowerSeries.coeff k ((hypInvUnitPowerSeries g a) ^ (k / 2)) - μ ^ k * c₀)
            ≤ v (μ ^ k * PowerSeries.coeff k ((hypInvUnitPowerSeries g a) ^ (k / 2))) +
                v (-(μ ^ k * c₀)) := by rw [sub_eq_add_neg]; exact v.add_le _ _
          _ = v (μ ^ k * PowerSeries.coeff k ((hypInvUnitPowerSeries g a) ^ (k / 2))) +
                v (μ ^ k * c₀) := by rw [v.map_neg]
          _ ≤ 1 / 2 + 1 / 2 := add_le_add hp1 hp2
          _ = 1 := by norm_num
      · rw [HahnSeries.coeff_single_of_ne hz0, sub_zero, v.map_mul, map_pow, mul_comm]
        exact hQ_le1 n
  · intro i
    fin_cases i
    dsimp [c]
    rw [Finsupp.sum_single_index (by simp)]
    simp [hφ_u]

lemma sum_infinitePlace_log_max_le_logHeight₁ {F : Type*} [Field F] [NumberField F]
    (x : F) :
    (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max 1 (v x))) ≤
      Height.logHeight₁ x := by
  have hmul_eq := NumberField.mulHeight₁_eq x
  have hinf_ge1 : ∀ v : InfinitePlace F, 1 ≤ (max (v x) 1) ^ v.mult :=
    fun v => one_le_pow₀ (le_max_right _ _)
  have hinf_pos : 0 < ∏ v : InfinitePlace F, (max (v x) 1) ^ v.mult :=
    Finset.prod_pos fun v _ => lt_of_lt_of_le zero_lt_one (hinf_ge1 v)
  have hfin_ge1 : 1 ≤ ∏ᶠ w : FinitePlace F, max (w x) 1 := by
    by_cases hx : x = 0
    · subst hx
      have h1 : (fun w : FinitePlace F => max (w (0 : F)) 1) = fun _ => (1 : ℝ) := by
        ext w; simp
      rw [h1, finprod_one]
    · have hsupp : (Function.mulSupport fun w : FinitePlace F => max (w x) 1).Finite := by
        refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
        rw [Function.mem_mulSupport] at hw ⊢
        exact fun h1 => hw (by rw [h1, max_self])
      rw [finprod_eq_prod _ hsupp]
      exact Finset.prod_induction _ (fun r : ℝ => 1 ≤ r) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun w _ => le_max_right _ _)
  have hprod_le :
      (∏ v : InfinitePlace F, (max (v x) 1) ^ v.mult) ≤ Height.mulHeight₁ x := by
    rw [hmul_eq]
    exact le_mul_of_one_le_right (le_of_lt hinf_pos) hfin_ge1
  rw [Height.logHeight₁_eq_log_mulHeight₁]
  have hlog := Real.log_le_log hinf_pos hprod_le
  rw [Real.log_prod (fun v _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (hinf_ge1 v)))] at hlog
  refine le_trans ?_ hlog
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Real.log_pow, max_comm]

/-- Local nonarchimedean `FormalIsDisc` witness on `hyperellipticSubalgebra g a` (no point needed). -/
lemma local_nonarchimedean_formalIsDisc {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
    {g : ℕ} (_hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    {ν : F} (hν : ν ≠ 0)
    (ha_ν : ∀ j : Fin (2 * g + 1), v (a j) * (v ν) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1) :
    FormalIsDisc g v
      ((DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν).comp
        (hyperellipticSubalgebra g a).val) ν := by
  let ι := (DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν).comp
    (hyperellipticSubalgebra g a).val
  refine ⟨hν, fun f => ⟨DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hν f.1,
    DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hν f.1⟩,
    fun k hk => ?_⟩
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  let u_pol : hyperellipticSubalgebra g a :=
    if Even k then xA ^ (k / 2) else xA ^ ((k - (2 * g + 1)) / 2) * yA
  have hpol_val : u_pol.1 =
      HahnSeries.single (-(k : ℤ)) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) := by
    rw [← hyperelliptic_polarMonomial_eq g a hk.1]
    dsimp [u_pol, xA, yA]; split_ifs <;> rfl
  let Q : PowerSeries F := (hypInvUnitPowerSeries g a) ^ (k / 2)
  have hQ0 : PowerSeries.coeff 0 Q = 1 := by
    dsimp [Q]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_hypInvUnitPowerSeries, one_pow]
  have hcoeff_lt : ∀ z < -(k : ℤ), u_pol.1.coeff z = 0 := by
    intro z hz
    rw [hpol_val, HahnSeries.coeff_single_mul, one_mul]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨m, hm⟩ => by
      change (m : ℤ) = z - -(k : ℤ) at hm; omega
  have hcoeff_eq : u_pol.1.coeff (-(k : ℤ)) = 1 := by
    rw [hpol_val, HahnSeries.coeff_single_mul, one_mul, sub_self]
    change (HahnSeries.ofPowerSeries ℤ F Q).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff, hQ0]
  have hu_ne : u_pol.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff_eq, h0]; rfl)
  have hu_ord : u_pol.1.order = -(k : ℤ) := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hcoeff_eq ▸ one_ne_zero)
    · by_contra hlt; push Not at hlt
      exact hu_ne (HahnSeries.coeff_order_eq_zero.mp (hcoeff_lt _ hlt))
  have hu_lc : u_pol.1.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hu_ord, hcoeff_eq]
  let f : F⸨X⸩ := (ν ^ k) • ι u_pol
  have hf_mem : f ∈ Submodule.span F (Set.range ι) :=
    Submodule.smul_mem _ (ν ^ k) (Submodule.subset_span ⟨u_pol, rfl⟩)
  have hιu_ord : (ι u_pol).order = -(k : ℤ) := by
    rw [show ι u_pol = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν u_pol.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hν u_pol.1, hu_ord]
  have hιu_ne : ι u_pol ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hιu_ord
    have : 1 ≤ k := by have := hk.1; omega
    omega
  obtain ⟨hsm_ord, hsm_lc⟩ := laurent_smul_order_and_leadingCoeff (pow_ne_zero k hν) hιu_ne
  have hf_ord : f.order = -(k : ℤ) := by rw [hsm_ord, hιu_ord]
  have hf_lc : f.leadingCoeff = 1 := by
    rw [hsm_lc,
      show ι u_pol = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hν u_pol.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hν u_pol.1,
      hu_ord, hu_lc, Algebra.algebraMap_self_apply, mul_one, ← zpow_natCast, ← zpow_add₀ hν]
    simp
  have hQ_bound := hypInvUnitPowerSeries_nonarchimedean_bound hv a (v.pos hν) ha_ν (k / 2)
  refine ⟨f, hf_mem, hf_ord, hf_lc, fun z => ?_⟩
  change v (((ν ^ k) • ι u_pol).coeff z) ≤ 1
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  change v (ν ^ k * (ν ^ z * algebraMap F F (u_pol.1.coeff z))) ≤ 1
  rw [Algebra.algebraMap_self_apply]
  by_cases hz_lt : z < -(k : ℤ)
  · simp [hcoeff_lt z hz_lt]
  · push Not at hz_lt
    let n : ℕ := (z + (k : ℤ)).toNat
    have hn_eq : (n : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
    have hpow_z : ν ^ k * ν ^ z = ν ^ n := by
      rw [← zpow_natCast ν k, ← zpow_add₀ hν, add_comm, ← hn_eq, zpow_natCast]
    rw [← mul_assoc, hpow_z, hpol_val, HahnSeries.coeff_single_mul, one_mul,
      show z - -(k : ℤ) = (n : ℤ) by omega, HahnSeries.ofPowerSeries_apply_coeff,
      v.map_mul, map_pow, mul_comm]
    exact hQ_bound n

/-- Local archimedean `FormalIsDisc` witness on `hyperellipticSubalgebra g a` (no point needed). -/
lemma local_archimedean_formalIsDisc {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    {μ : F} (hμ : μ ≠ 0)
    (ha_μ : ∀ j : Fin (2 * g + 1),
      v (a j) * ((16 : ℝ) ^ (2 * g) * v μ) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤
        1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
          ((16 : ℝ) ^ (2 * g)))) :
    FormalIsDisc g v
      ((DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ).comp
        (hyperellipticSubalgebra g a).val) μ := by
  let ι := (DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ).comp
    (hyperellipticSubalgebra g a).val
  refine ⟨hμ, fun f => ⟨DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hμ f.1,
    DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hμ f.1⟩,
    fun k hk => ?_⟩
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  let u_pol : hyperellipticSubalgebra g a :=
    if Even k then xA ^ (k / 2) else xA ^ ((k - (2 * g + 1)) / 2) * yA
  have hpol_val : u_pol.1 =
      HahnSeries.single (-(k : ℤ)) (1 : F) *
        HahnSeries.ofPowerSeries ℤ F ((hypInvUnitPowerSeries g a) ^ (k / 2)) := by
    rw [← hyperelliptic_polarMonomial_eq g a hk.1]
    dsimp [u_pol, xA, yA]; split_ifs <;> rfl
  let Q : PowerSeries F := (hypInvUnitPowerSeries g a) ^ (k / 2)
  have hQ0 : PowerSeries.coeff 0 Q = 1 := by
    dsimp [Q]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_hypInvUnitPowerSeries, one_pow]
  have hcoeff_lt : ∀ z < -(k : ℤ), u_pol.1.coeff z = 0 := by
    intro z hz
    rw [hpol_val, HahnSeries.coeff_single_mul, one_mul]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨m, hm⟩ => by
      change (m : ℤ) = z - -(k : ℤ) at hm; omega
  have hcoeff_eq : u_pol.1.coeff (-(k : ℤ)) = 1 := by
    rw [hpol_val, HahnSeries.coeff_single_mul, one_mul, sub_self]
    change (HahnSeries.ofPowerSeries ℤ F Q).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff, hQ0]
  have hu_ne : u_pol.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hcoeff_eq, h0]; rfl)
  have hu_ord : u_pol.1.order = -(k : ℤ) := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hcoeff_eq ▸ one_ne_zero)
    · by_contra hlt; push Not at hlt
      exact hu_ne (HahnSeries.coeff_order_eq_zero.mp (hcoeff_lt _ hlt))
  have hu_lc : u_pol.1.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hu_ord, hcoeff_eq]
  let f : F⸨X⸩ := (μ ^ k) • ι u_pol
  have hf_mem : f ∈ Submodule.span F (Set.range ι) :=
    Submodule.smul_mem _ (μ ^ k) (Submodule.subset_span ⟨u_pol, rfl⟩)
  have hιu_ord : (ι u_pol).order = -(k : ℤ) := by
    rw [show ι u_pol = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ u_pol.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_order (F := F) (E := F) hμ u_pol.1, hu_ord]
  have hιu_ne : ι u_pol ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hιu_ord
    have : 1 ≤ k := by have := hk.1; omega
    omega
  obtain ⟨hsm_ord, hsm_lc⟩ := laurent_smul_order_and_leadingCoeff (pow_ne_zero k hμ) hιu_ne
  have hf_ord : f.order = -(k : ℤ) := by rw [hsm_ord, hιu_ord]
  have hf_lc : f.leadingCoeff = 1 := by
    rw [hsm_lc,
      show ι u_pol = DivisorDiscWeilHyperelliptic.laurentScaleAlgHom (F := F) (E := F) hμ u_pol.1 from rfl,
      DivisorDiscWeilHyperelliptic.laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hμ u_pol.1,
      hu_ord, hu_lc, Algebra.algebraMap_self_apply, mul_one, ← zpow_natCast, ← zpow_add₀ hμ]
    simp
  have hk2_le : k / 2 ≤ 2 * g := by have := hk.2; omega
  obtain ⟨hQ_le1, _⟩ :=
    hypInvUnitPowerSeries_archimedean_bound v hg a (v.nonneg μ) ha_μ hk2_le
  refine ⟨f, hf_mem, hf_ord, hf_lc, fun z => ?_⟩
  change v (((μ ^ k) • ι u_pol).coeff z) ≤ 1
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  change v (μ ^ k * (μ ^ z * algebraMap F F (u_pol.1.coeff z))) ≤ 1
  rw [Algebra.algebraMap_self_apply]
  by_cases hz_lt : z < -(k : ℤ)
  · simp [hcoeff_lt z hz_lt]
  · push Not at hz_lt
    let n : ℕ := (z + (k : ℤ)).toNat
    have hn_eq : (n : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
    have hpow_z : μ ^ k * μ ^ z = μ ^ n := by
      rw [← zpow_natCast μ k, ← zpow_add₀ hμ, add_comm, ← hn_eq, zpow_natCast]
    rw [← mul_assoc, hpow_z, hpol_val, HahnSeries.coeff_single_mul, one_mul,
      show z - -(k : ℤ) = (n : ℤ) by omega, HahnSeries.ofPowerSeries_apply_coeff,
      v.map_mul, map_pow, mul_comm]
    exact hQ_le1 n

/-- Shared archimedean curve-envelope bound for `K_g = 64 (2g + 2) (4g + 3)^2 16^(4g + 2)`. -/
lemma arch_curve_envelope_coeff_bound {g : ℕ} (_hg : 1 ≤ g)
    {A_curve r val_a : ℝ} (hA : 1 ≤ A_curve) (hr : 0 ≤ r) (_hval_nn : 0 ≤ val_a)
    (hval_le : val_a ≤ A_curve) {dj : ℕ} (hdj : 1 ≤ dj)
    (hr_le : r ≤ 1 / ((64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
      ((16 : ℝ) ^ (4 * g + 2))) * A_curve)) :
    val_a * ((16 : ℝ) ^ (2 * g) * r) ^ (2 * dj) ≤
      1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
        ((16 : ℝ) ^ (2 * g))) := by
  let K_g : ℝ :=
    64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (4 * g + 2))
  have hKg_ge : (16 : ℝ) ^ (2 * g) ≤ K_g := by
    dsimp [K_g]
    have h1 : (1 : ℝ) ≤ 64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((2 * g + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * g + 2 by omega)
      have : (1 : ℝ) ≤ ((4 * g + 3 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * g + 3 by omega))
      nlinarith
    have h2 : (16 : ℝ) ^ (2 * g) ≤ (16 : ℝ) ^ (4 * g + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [show (0 : ℝ) < (16 : ℝ) ^ (2 * g) by positivity]
  have hKA_pos : 0 < K_g * A_curve := by
    have : (1 : ℝ) ≤ K_g := (one_le_pow₀ (by norm_num)).trans hKg_ge
    positivity
  have hρ_le_quot : (16 : ℝ) ^ (2 * g) * r ≤ (16 : ℝ) ^ (2 * g) / (K_g * A_curve) := by
    calc
      (16 : ℝ) ^ (2 * g) * r
        ≤ (16 : ℝ) ^ (2 * g) * (1 / (K_g * A_curve)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (16 : ℝ) ^ (2 * g) / (K_g * A_curve) := by ring
  have hρ_le1 : (16 : ℝ) ^ (2 * g) * r ≤ 1 := by
    refine hρ_le_quot.trans ?_
    rw [div_le_one hKA_pos]
    calc
      (16 : ℝ) ^ (2 * g) ≤ K_g * 1 := by linarith
      _ ≤ K_g * A_curve := mul_le_mul_of_nonneg_left hA (by positivity)
  have hpow_le2 : ((16 : ℝ) ^ (2 * g) * r) ^ (2 * dj) ≤ ((16 : ℝ) ^ (2 * g) * r) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) hρ_le1 (by omega)
  calc
    val_a * ((16 : ℝ) ^ (2 * g) * r) ^ (2 * dj)
      ≤ A_curve * (((16 : ℝ) ^ (2 * g) * r) ^ 2) :=
        mul_le_mul hval_le hpow_le2 (by positivity) (by positivity)
    _ ≤ A_curve * (((16 : ℝ) ^ (2 * g) / (K_g * A_curve)) ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_le_quot 2) (by positivity)
    _ ≤ (16 : ℝ) ^ (4 * g) / (K_g ^ 2) := by
        rw [div_pow, ← pow_mul, show 2 * g * 2 = 4 * g by omega, mul_pow, mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          A_curve * (16 : ℝ) ^ (4 * g) * K_g ^ 2
            = ((16 : ℝ) ^ (4 * g) * K_g ^ 2) * A_curve := by ring
          _ ≤ ((16 : ℝ) ^ (4 * g) * K_g ^ 2) * (A_curve ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith [hA]) (by positivity)
          _ = (16 : ℝ) ^ (4 * g) * (K_g ^ 2 * A_curve ^ 2) := by ring
    _ ≤ 1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
          ((16 : ℝ) ^ (2 * g))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        dsimp [K_g]
        have h16_split : ((16 : ℝ) ^ (4 * g + 2)) ^ 2 =
            (16 : ℝ) ^ (4 * g) * (16 : ℝ) ^ (2 * g) * (16 : ℝ) ^ (2 * g + 4) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have h16_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ (2 * g + 4) := one_le_pow₀ (by norm_num)
        have hfac1 : ((2 * g + 1 : ℕ) : ℝ) ≤ (((2 * g + 2 : ℕ) : ℝ) ^ 2) := by
          have h1 : (1 : ℝ) ≤ ((2 * g + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ 2 * g + 2 by omega)
          have h2 : ((2 * g + 1 : ℕ) : ℝ) ≤ ((2 * g + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * g + 1 ≤ 2 * g + 2 by omega)
          nlinarith
        have hfac2 : (1 : ℝ) ≤ (((4 * g + 3 : ℕ) : ℝ) ^ 2) :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * g + 3 by omega))
        have hm1 : (32 : ℝ) * ((2 * g + 1 : ℕ) : ℝ) ≤
            64 ^ 2 * (((2 * g + 2 : ℕ) : ℝ) ^ 2) := by nlinarith
        have hm2 : (((4 * g + 3 : ℕ) : ℝ) ^ 2) ≤
            ((((4 * g + 3 : ℕ) : ℝ) ^ 2) ^ 2) * ((16 : ℝ) ^ (2 * g + 4)) := by
          calc
            (((4 * g + 3 : ℕ) : ℝ) ^ 2)
              ≤ ((((4 * g + 3 : ℕ) : ℝ) ^ 2) ^ 2) * 1 := by nlinarith
            _ ≤ ((((4 * g + 3 : ℕ) : ℝ) ^ 2) ^ 2) * ((16 : ℝ) ^ (2 * g + 4)) :=
                mul_le_mul_of_nonneg_left h16_ge1 (by positivity)
        calc
          (16 : ℝ) ^ (4 * g) *
              (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
                ((16 : ℝ) ^ (2 * g)))
            = ((16 : ℝ) ^ (4 * g) * (16 : ℝ) ^ (2 * g)) *
                ((32 * ((2 * g + 1 : ℕ) : ℝ)) * (((4 * g + 3 : ℕ) : ℝ) ^ 2)) := by ring
          _ ≤ ((16 : ℝ) ^ (4 * g) * (16 : ℝ) ^ (2 * g)) *
                ((64 ^ 2 * (((2 * g + 2 : ℕ) : ℝ) ^ 2)) *
                  (((((4 * g + 3 : ℕ) : ℝ) ^ 2) ^ 2) * ((16 : ℝ) ^ (2 * g + 4)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hm1 hm2 (by positivity) (by positivity)) (by positivity)
          _ = (64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
                ((16 : ℝ) ^ (4 * g + 2))) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, h16_split]; ring

/-- **All-Genus Constructive Linear Upper Bound on `FormalDivisorHeightLe g`**:
For **every** genus `g ≥ 1`, **every** algebraic number field `F`, and **every** coefficient tuple
`a : Fin (2 * g + 1) → F` (even without `Squarefree`), there exists an explicit nonnegative curve
constant `c₊ ≥ 0` such that **every** `F`-rational affine point `(x₀, y₀) ∈ F × F` on
`y^2 = hyperellipticPoly g a (x)` satisfies
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) ((([F : ℚ] + 1 / 2) * Height.logHeight₁ x₀ + c₊))`. -/
theorem allGenus_hyperelliptic_formalDivisorHeightLe_linear_upper_bound
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) :
    ∃ c_pos : ℝ, 0 ≤ c_pos ∧
      ∀ (x₀ y₀ : F) (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)),
        FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt))
          (((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c_pos) := by
  have hint_a : ∀ j : Fin (2 * g + 1),
      ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : F) * a j) := by
    intro j
    obtain ⟨m, hm, _, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (a j)
    exact ⟨m, hm, hint⟩
  let m_a : Fin (2 * g + 1) → ℕ := fun j => Classical.choose (hint_a j)
  have hm_a_ne : ∀ j, m_a j ≠ 0 := fun j => (Classical.choose_spec (hint_a j)).1
  have hm_a_int : ∀ j, IsIntegral ℤ ((m_a j : F) * a j) :=
    fun j => (Classical.choose_spec (hint_a j)).2
  let M_a : ℕ := ∏ j : Fin (2 * g + 1), m_a j
  have hMa_ne : M_a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hm_a_ne j
  have hMa_ge1 : (1 : ℝ) ≤ (M_a : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hMa_ne)
  have hMa_int : ∀ j : Fin (2 * g + 1), IsIntegral ℤ ((M_a : F) * a j) := by
    intro j
    let q : ℕ := ∏ i ∈ Finset.univ.erase j, m_a i
    have hEq : (M_a : F) * a j = (q : F) * ((m_a j : F) * a j) := by
      have hp : M_a = q * m_a j :=
        (Finset.prod_erase_mul Finset.univ m_a (Finset.mem_univ j)).symm
      rw [hp]; push_cast; ring
    have hq_alg : (q : F) = algebraMap ℤ F (q : ℤ) := by simp
    rw [hEq, hq_alg]
    exact isIntegral_algebraMap.mul (hm_a_int j)
  let K_g : ℝ :=
    64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (4 * g + 2))
  have hKg_ge1 : (1 : ℝ) ≤ K_g := by
    dsimp [K_g]
    have h1 : (1 : ℝ) ≤ ((2 * g + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * g + 2 by omega)
    have h2 : (1 : ℝ) ≤ (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (4 * g + 2)) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * g + 3 by omega)))
        (one_le_pow₀ (by norm_num))
    nlinarith
  let A_curve : ℝ := 1 + ∑ v : InfinitePlace F, ∑ j : Fin (2 * g + 1), v (a j)
  have hA_ge1 : (1 : ℝ) ≤ A_curve := by
    dsimp [A_curve]
    have : (0 : ℝ) ≤ ∑ v : InfinitePlace F, ∑ j : Fin (2 * g + 1), v (a j) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ => AbsoluteValue.nonneg _ _
    linarith
  let c_pos : ℝ :=
    (Module.finrank ℚ F : ℝ) * (Real.log (M_a : ℝ) + Real.log (K_g * A_curve + 2))
  have hc_nn : 0 ≤ c_pos := by
    dsimp [c_pos]
    refine mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hMa_ge1) ?_)
    exact Real.log_nonneg (by nlinarith)
  refine ⟨c_pos, hc_nn, fun x₀ y₀ hpt => ?_⟩
  have hnonconst : ∃ u ∈ hyperellipticSubalgebra g a, u.order < 0 := by
    refine ⟨hyperellipticX g a, hyperellipticX_mem g a, ?_⟩
    rw [(hyperellipticX_order_and_leadingCoeff g a).2.1]
    norm_num
  let φ := hyperellipticPointAlgHom hpt
  rw [formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe g φ hnonconst]
  obtain ⟨m_x, hmx_ne, hmx_le, hmx_int⟩ := NumberField.exists_nat_le_mulHeight₁ x₀
  have hmx_ge1 : (1 : ℝ) ≤ (m_x : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmx_ne)
  have hlog_mx : Real.log (m_x : ℝ) ≤ Height.logHeight₁ x₀ := by
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hmx_ge1) hmx_le
  let c_fin_nat : ℕ := m_x * M_a
  have hc_fin_ne : c_fin_nat ≠ 0 := mul_ne_zero hmx_ne hMa_ne
  let ν₀ : F := (c_fin_nat : F)
  have hν₀_ne : ν₀ ≠ 0 := Nat.cast_ne_zero.mpr hc_fin_ne
  let N_arch : InfinitePlace F → ℕ :=
    fun v => Nat.ceil (K_g * A_curve * Real.sqrt (max 1 (v x₀))) + 1
  have hN_ne : ∀ v, N_arch v ≠ 0 := fun _ => by dsimp [N_arch]; omega
  let μ : InfinitePlace F → F := fun v => ((N_arch v : F))⁻¹
  let ν : FinitePlace F → F := fun _ => ν₀
  refine ⟨F, inferInstance, inferInstance, Algebra.id F, μ, ν, ?_, ?_,
    FinitePlace.hasFiniteMulSupport hν₀_ne, ?_⟩
  · intro v
    let vv : AbsoluteValue F ℝ := v.1
    have hNv_F_ne : (N_arch v : F) ≠ 0 := Nat.cast_ne_zero.mpr (hN_ne v)
    have hμv_ne : μ v ≠ 0 := inv_ne_zero hNv_F_ne
    have hv_N : vv (N_arch v : F) = (N_arch v : ℝ) := by
      change v (N_arch v : F) = (N_arch v : ℝ)
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hv_μ : vv (μ v) = ((N_arch v : ℝ))⁻¹ := by
      dsimp [μ]; rw [map_inv₀, hv_N]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (max 1 (v x₀)) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; exact le_max_left _ _
    have hNv_ge : K_g * A_curve * Real.sqrt (max 1 (v x₀)) ≤ (N_arch v : ℝ) := by
      dsimp [N_arch]; push_cast
      linarith [Nat.le_ceil (K_g * A_curve * Real.sqrt (max 1 (v x₀)))]
    have hNv_ge_KA : K_g * A_curve ≤ (N_arch v : ℝ) := by
      calc
        K_g * A_curve = K_g * A_curve * 1 := (mul_one _).symm
        _ ≤ K_g * A_curve * Real.sqrt (max 1 (v x₀)) :=
            mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
        _ ≤ (N_arch v : ℝ) := hNv_ge
    have hNv_ge_K : K_g ≤ (N_arch v : ℝ) := by
      calc
        K_g = K_g * 1 := (mul_one _).symm
        _ ≤ K_g * A_curve := mul_le_mul_of_nonneg_left hA_ge1 (by positivity)
        _ ≤ (N_arch v : ℝ) := hNv_ge_KA
    have hNv_pos : (0 : ℝ) < (N_arch v : ℝ) := lt_of_lt_of_le zero_lt_one (hKg_ge1.trans hNv_ge_K)
    have hμ_le1 : vv (μ v) ≤ 1 := by
      rw [hv_μ, inv_le_one₀ hNv_pos]; exact hKg_ge1.trans hNv_ge_K
    have hr_le : vv (μ v) ≤ 1 / (K_g * A_curve) := by
      rw [hv_μ, one_div]; exact inv_anti₀ (by positivity) hNv_ge_KA
    have ha_μ : ∀ j : Fin (2 * g + 1),
        vv (a j) * ((16 : ℝ) ^ (2 * g) * vv (μ v)) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤
          1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
            ((16 : ℝ) ^ (2 * g))) := by
      intro j
      have hva_le : vv (a j) ≤ A_curve := by
        change v (a j) ≤ A_curve
        dsimp [A_curve]
        have h1 : v (a j) ≤ ∑ i : Fin (2 * g + 1), v (a i) :=
          Finset.single_le_sum (fun i _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ j)
        have h2 : (∑ i : Fin (2 * g + 1), v (a i)) ≤
            ∑ u : InfinitePlace F, ∑ i : Fin (2 * g + 1), u (a i) :=
          Finset.single_le_sum (f := fun u : InfinitePlace F => ∑ i : Fin (2 * g + 1), u (a i))
            (fun u _ => Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ v)
        linarith
      exact arch_curve_envelope_coeff_bound hg hA_ge1 (vv.nonneg _) (vv.nonneg _) hva_le
        (by have := j.2; omega) hr_le
    have hx_μ : vv x₀ * (vv (μ v)) ^ 2 ≤ 1 / (8 * ((2 * g + 2 : ℕ) : ℝ)) := by
      have hx_max : vv x₀ ≤ (Real.sqrt (max 1 (v x₀))) ^ 2 := by
        change v x₀ ≤ _
        rw [Real.sq_sqrt (by positivity)]; exact le_max_right 1 _
      have hN_sq : K_g ^ 2 * (Real.sqrt (max 1 (v x₀))) ^ 2 ≤ (N_arch v : ℝ) ^ 2 := by
        have h1 : K_g * Real.sqrt (max 1 (v x₀)) ≤ (N_arch v : ℝ) := by
          calc
            K_g * Real.sqrt (max 1 (v x₀))
              ≤ K_g * A_curve * Real.sqrt (max 1 (v x₀)) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hA_ge1)
                  (by positivity)
            _ ≤ (N_arch v : ℝ) := hNv_ge
        nlinarith [show (0 : ℝ) ≤ K_g * Real.sqrt (max 1 (v x₀)) by positivity]
      rw [hv_μ, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hK_dom : 8 * ((2 * g + 2 : ℕ) : ℝ) ≤ K_g ^ 2 := by
        dsimp [K_g]
        have h1 : (1 : ℝ) ≤ (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (4 * g + 2)) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * g + 3 by omega)))
            (one_le_pow₀ (by norm_num))
        have h2 : (1 : ℝ) ≤ ((2 * g + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ 2 * g + 2 by omega)
        nlinarith
      nlinarith [vv.nonneg x₀]
    exact ⟨_, local_archimedean_formalIsMarkedDisc vv hg a hpt hμv_ne hμ_le1 ha_μ hx_μ⟩
  · intro w
    let vw : AbsoluteValue F ℝ := w.1
    have hna : IsNonarchimedean vw := FinitePlace.add_le w
    obtain ⟨hnat_le, hint_le⟩ := nonarchimedean_le_one_of_isIntegral_int hna
    have hν_le1 : vw (ν w) ≤ 1 := hnat_le c_fin_nat
    have ha_ν : ∀ j : Fin (2 * g + 1),
        vw (a j) * (vw (ν w)) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1 := by
      intro j
      let dj : ℕ := 2 * g + 1 - (j : ℕ)
      have hdj_pos : 1 ≤ dj := by have := j.2; omega
      have hrew : a j * (ν w) ^ (2 * dj) =
          ((M_a : F) * a j) * ((m_x : F) ^ (2 * dj) * (M_a : F) ^ (2 * dj - 1)) := by
        dsimp [ν, ν₀, c_fin_nat]; push_cast
        rw [mul_pow]
        have hM_pow : (M_a : F) ^ (2 * dj) = (M_a : F) * (M_a : F) ^ (2 * dj - 1) := by
          conv_lhs => rw [show 2 * dj = (2 * dj - 1) + 1 by omega, pow_succ']
        rw [hM_pow]; ring
      have hprod_le : vw (a j * (ν w) ^ (2 * dj)) ≤ 1 := by
        rw [hrew, vw.map_mul ((M_a : F) * a j), vw.map_mul ((m_x : F) ^ (2 * dj)),
          vw.map_pow, vw.map_pow]
        calc
          vw ((M_a : F) * a j) * (vw (m_x : F) ^ (2 * dj) * vw (M_a : F) ^ (2 * dj - 1))
            ≤ 1 * (1 * 1) := mul_le_mul (hint_le _ (hMa_int j))
                (mul_le_mul (pow_le_one₀ (vw.nonneg _) (hnat_le m_x))
                  (pow_le_one₀ (vw.nonneg _) (hnat_le M_a)) (by positivity) zero_le_one)
                (by positivity) zero_le_one
          _ = 1 := by ring
      rwa [vw.map_mul, vw.map_pow] at hprod_le
    have hx_ν : vw x₀ * (vw (ν w)) ^ 2 ≤ 1 := by
      have hrew : x₀ * (ν w) ^ 2 = ((m_x : F) * x₀) * ((m_x : F) * (M_a : F) ^ 2) := by
        dsimp [ν, ν₀, c_fin_nat]; push_cast; ring
      have hprod_le : vw (x₀ * (ν w) ^ 2) ≤ 1 := by
        rw [hrew, vw.map_mul ((m_x : F) * x₀) ((m_x : F) * (M_a : F) ^ 2),
          vw.map_mul (m_x : F) ((M_a : F) ^ 2), vw.map_pow]
        calc
          vw ((m_x : F) * x₀) * (vw (m_x : F) * vw (M_a : F) ^ 2)
            ≤ 1 * (1 * 1) := mul_le_mul (hint_le _ hmx_int)
                (mul_le_mul (hnat_le m_x) (pow_le_one₀ (vw.nonneg _) (hnat_le M_a))
                  (by positivity) zero_le_one)
                (by positivity) zero_le_one
          _ = 1 := by ring
      rwa [vw.map_mul, vw.map_pow] at hprod_le
    exact ⟨_, local_nonarchimedean_formalIsMarkedDisc hna hg a hpt hν₀_ne hν_le1 ha_ν hx_ν⟩
  · have hself : (Module.finrank F F : ℝ) = 1 := by exact_mod_cast (Module.finrank_self F)
    rw [hself, one_mul]
    have hpf_ν := log_product_formula_sum_eq_zero hν₀_ne
    have hfin_bound :
        -(∑ᶠ w : FinitePlace F, Real.log (w (ν w))) ≤
          (Module.finrank ℚ F : ℝ) * Height.logHeight₁ x₀ +
            (Module.finrank ℚ F : ℝ) * Real.log (M_a : ℝ) := by
      have heq_inf : -(∑ᶠ w : FinitePlace F, Real.log (w ν₀)) =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ν₀) := by linarith
      dsimp only [ν]
      rw [heq_inf]
      have hv_ν : ∀ v : InfinitePlace F,
          Real.log (v ν₀) = Real.log (m_x : ℝ) + Real.log (M_a : ℝ) := by
        intro v
        have hv_val : v ν₀ = (m_x : ℝ) * (M_a : ℝ) := by
          dsimp [ν₀, c_fin_nat]
          rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
          push_cast; rfl
        rw [hv_val, Real.log_mul (by positivity) (by positivity)]
      simp_rw [hv_ν, ← Finset.sum_mul]
      have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := F)
      rw [hmult]
      have hdeg_nn : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by positivity
      nlinarith
    have hinf_bound :
        -(∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (μ v))) ≤
          (1 / 2 : ℝ) * Height.logHeight₁ x₀ +
            (Module.finrank ℚ F : ℝ) * Real.log (K_g * A_curve + 2) := by
      rw [← Finset.sum_neg_distrib]
      have hterm : ∀ v : InfinitePlace F,
          -((v.mult : ℝ) * Real.log (v (μ v))) ≤
            (v.mult : ℝ) * ((1 / 2 : ℝ) * Real.log (max 1 (v x₀)) +
              Real.log (K_g * A_curve + 2)) := by
        intro v
        have hv_N : v (N_arch v : F) = (N_arch v : ℝ) := by
          rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
        have hv_μ : v (μ v) = ((N_arch v : ℝ))⁻¹ := by
          dsimp [μ]; rw [map_inv₀, hv_N]
        rw [hv_μ, Real.log_inv, mul_neg, neg_neg]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (max 1 (v x₀)) := by
          rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; exact le_max_left _ _
        have hNv_pos : (0 : ℝ) < (N_arch v : ℝ) := by
          dsimp [N_arch]; positivity
        have hNv_le : (N_arch v : ℝ) ≤
            (K_g * A_curve + 2) * Real.sqrt (max 1 (v x₀)) := by
          dsimp [N_arch]; push_cast
          have hceil : (Nat.ceil (K_g * A_curve * Real.sqrt (max 1 (v x₀))) : ℝ) <
              K_g * A_curve * Real.sqrt (max 1 (v x₀)) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          nlinarith
        have hlog_le := Real.log_le_log hNv_pos hNv_le
        rw [Real.log_mul (by nlinarith) (by positivity),
          Real.log_sqrt (by positivity)] at hlog_le
        linarith
      refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
      have hsplit_sum :
          (∑ v : InfinitePlace F,
              (v.mult : ℝ) * ((1 / 2 : ℝ) * Real.log (max 1 (v x₀)) +
                Real.log (K_g * A_curve + 2))) =
            (1 / 2 : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max 1 (v x₀))) +
              (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (K_g * A_curve + 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsplit_sum]
      have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := F)
      rw [hmult]
      have hmax_sum := sum_infinitePlace_log_max_le_logHeight₁ x₀
      linarith
    dsimp [c_pos]
    linarith

/-- **Unconditional All-Genus Non-Vacuity (`Set.Nonempty`) of `FormalHeightLe g`**:
For **every** genus `g ≥ 1`, **every** algebraic number field `F`, and **every** coefficient tuple
`a : Fin (2 * g + 1) → F`, `{h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}` is
nonempty (and on squarefree curves is both `Set.Nonempty` and `BddBelow`). -/
theorem allGenus_hyperelliptic_formalHeightLe_nonempty
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) :
    {h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}.Nonempty := by
  have hint_a : ∀ j : Fin (2 * g + 1),
      ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : F) * a j) := by
    intro j
    obtain ⟨m, hm, _, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (a j)
    exact ⟨m, hm, hint⟩
  let m_a : Fin (2 * g + 1) → ℕ := fun j => Classical.choose (hint_a j)
  have hm_a_ne : ∀ j, m_a j ≠ 0 := fun j => (Classical.choose_spec (hint_a j)).1
  have hm_a_int : ∀ j, IsIntegral ℤ ((m_a j : F) * a j) :=
    fun j => (Classical.choose_spec (hint_a j)).2
  let M_a : ℕ := ∏ j : Fin (2 * g + 1), m_a j
  have hMa_ne : M_a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hm_a_ne j
  have hMa_int : ∀ j : Fin (2 * g + 1), IsIntegral ℤ ((M_a : F) * a j) := by
    intro j
    let q : ℕ := ∏ i ∈ Finset.univ.erase j, m_a i
    have hEq : (M_a : F) * a j = (q : F) * ((m_a j : F) * a j) := by
      have hp : M_a = q * m_a j :=
        (Finset.prod_erase_mul Finset.univ m_a (Finset.mem_univ j)).symm
      rw [hp]; push_cast; ring
    have hq_alg : (q : F) = algebraMap ℤ F (q : ℤ) := by simp
    rw [hEq, hq_alg]
    exact isIntegral_algebraMap.mul (hm_a_int j)
  let K_g : ℝ :=
    64 * ((2 * g + 2 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) * ((16 : ℝ) ^ (4 * g + 2))
  let A_curve : ℝ := 1 + ∑ v : InfinitePlace F, ∑ j : Fin (2 * g + 1), v (a j)
  have hA_ge1 : (1 : ℝ) ≤ A_curve := by
    dsimp [A_curve]
    have : (0 : ℝ) ≤ ∑ v : InfinitePlace F, ∑ j : Fin (2 * g + 1), v (a j) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ => AbsoluteValue.nonneg _ _
    linarith
  let N₀ : ℕ := Nat.ceil (K_g * A_curve) + 1
  have hN₀_ne : N₀ ≠ 0 := by dsimp [N₀]; omega
  let μ₀ : F := ((N₀ : F))⁻¹
  have hμ₀_ne : μ₀ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN₀_ne)
  let ν₀ : F := (M_a : F)
  have hν₀_ne : ν₀ ≠ 0 := Nat.cast_ne_zero.mpr hMa_ne
  let h_val : ℝ :=
    -((∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v μ₀)) +
      ∑ᶠ w : FinitePlace F, Real.log (w ν₀))
  refine ⟨h_val, F, inferInstance, inferInstance, Algebra.id F,
    fun _ => μ₀, fun _ => ν₀, ?_, ?_, FinitePlace.hasFiniteMulSupport hν₀_ne, ?_⟩
  · intro v
    let vv : AbsoluteValue F ℝ := v.1
    have hv_N : vv (N₀ : F) = (N₀ : ℝ) := by
      change v (N₀ : F) = (N₀ : ℝ)
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hv_μ : vv μ₀ = ((N₀ : ℝ))⁻¹ := by dsimp [μ₀]; rw [map_inv₀, hv_N]
    have hN_ge_KA : K_g * A_curve ≤ (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; linarith [Nat.le_ceil (K_g * A_curve)]
    have hKA_pos : 0 < K_g * A_curve := by
      dsimp [K_g]; positivity
    have hr_le : vv μ₀ ≤ 1 / (K_g * A_curve) := by
      rw [hv_μ, one_div]; exact inv_anti₀ hKA_pos hN_ge_KA
    have ha_μ : ∀ j : Fin (2 * g + 1),
        vv (a j) * ((16 : ℝ) ^ (2 * g) * vv μ₀) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤
          1 / (32 * ((2 * g + 1 : ℕ) : ℝ) * (((4 * g + 3 : ℕ) : ℝ) ^ 2) *
            ((16 : ℝ) ^ (2 * g))) := by
      intro j
      have hva_le : vv (a j) ≤ A_curve := by
        change v (a j) ≤ A_curve
        dsimp [A_curve]
        have h1 : v (a j) ≤ ∑ i : Fin (2 * g + 1), v (a i) :=
          Finset.single_le_sum (fun i _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ j)
        have h2 : (∑ i : Fin (2 * g + 1), v (a i)) ≤
            ∑ u : InfinitePlace F, ∑ i : Fin (2 * g + 1), u (a i) :=
          Finset.single_le_sum (f := fun u : InfinitePlace F => ∑ i : Fin (2 * g + 1), u (a i))
            (fun u _ => Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _) (Finset.mem_univ v)
        linarith
      exact arch_curve_envelope_coeff_bound hg hA_ge1 (vv.nonneg _) (vv.nonneg _) hva_le
        (by have := j.2; omega) hr_le
    exact ⟨_, local_archimedean_formalIsDisc vv hg a hμ₀_ne ha_μ⟩
  · intro w
    let vw : AbsoluteValue F ℝ := w.1
    have hna : IsNonarchimedean vw := FinitePlace.add_le w
    obtain ⟨hnat_le, hint_le⟩ := nonarchimedean_le_one_of_isIntegral_int hna
    have ha_ν : ∀ j : Fin (2 * g + 1),
        vw (a j) * (vw ν₀) ^ (2 * (2 * g + 1 - (j : ℕ))) ≤ 1 := by
      intro j
      let dj : ℕ := 2 * g + 1 - (j : ℕ)
      have hdj_pos : 1 ≤ dj := by have := j.2; omega
      have hrew : a j * ν₀ ^ (2 * dj) = ((M_a : F) * a j) * (M_a : F) ^ (2 * dj - 1) := by
        dsimp [ν₀]
        have hM_pow : (M_a : F) ^ (2 * dj) = (M_a : F) * (M_a : F) ^ (2 * dj - 1) := by
          conv_lhs => rw [show 2 * dj = (2 * dj - 1) + 1 by omega, pow_succ']
        rw [hM_pow]; ring
      have hprod_le : vw (a j * ν₀ ^ (2 * dj)) ≤ 1 := by
        rw [hrew, vw.map_mul ((M_a : F) * a j), vw.map_pow]
        calc
          vw ((M_a : F) * a j) * vw (M_a : F) ^ (2 * dj - 1)
            ≤ 1 * 1 := mul_le_mul (hint_le _ (hMa_int j))
                (pow_le_one₀ (vw.nonneg _) (hnat_le M_a)) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      rwa [vw.map_mul, vw.map_pow] at hprod_le
    exact ⟨_, local_nonarchimedean_formalIsDisc hna hg a hν₀_ne ha_ν⟩
  · have hself : (Module.finrank F F : ℝ) = 1 := by exact_mod_cast (Module.finrank_self F)
    rw [hself, one_mul]

/-! ## Section 4: Two-Sided Arakelov–Weil Formal-Disc Height Equivalence -/

lemma formalDivisorHeightLe_mono {F : Type} [Field F] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} {I : Ideal A} {h₁ h₂ : ℝ}
    (h : FormalDivisorHeightLe g I h₁) (hle : h₁ ≤ h₂) :
    FormalDivisorHeightLe g I h₂ := by
  obtain ⟨E, hFE, hNFE, hAlg, χ, μ, ν, hinj, hker, harch, hnonarch, hfin, hbound⟩ := h
  let _ : Field E := hFE
  let _ : Algebra F E := hAlg
  refine ⟨E, hFE, hNFE, hAlg, χ, μ, ν, hinj, hker, harch, hnonarch, hfin,
    hbound.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))⟩

/-- **All-Genus Two-Sided Arakelov–Weil Formal-Disc Height Equivalence (`g ≥ 1`)**:
For **every** genus `g ≥ 1`, **every** algebraic number field `F`, and **every** coefficient tuple
`a : Fin (2 * g + 1) → F` with `Squarefree (hyperellipticPoly g a)`, there exist curve constants
`c₋, c₊ : ℝ` such that for **every** `F`-rational affine point `(x₀, y₀) ∈ F × F` satisfying
`hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)`, the divisor formal-disc height set
`S = {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}` is both
`Set.Nonempty` and `BddBelow`, and its Arakelov infimum `sInf S` satisfies
`(1 / 2 : ℝ) * Height.logHeight₁ x₀ - c₋ ≤ sInf S ∧ sInf S ≤ ((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c₊`. -/
theorem allGenus_smooth_hyperelliptic_twoSided_formalDivisorHeight_sandwich
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) (hsq : Squarefree (hyperellipticPoly g a)) :
    ∃ (c_neg c_pos : ℝ),
      ∀ (x₀ y₀ : F) (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)),
        let S := {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}
        S.Nonempty ∧ BddBelow S ∧
          (1 / 2 : ℝ) * Height.logHeight₁ x₀ - c_neg ≤ sInf S ∧
          sInf S ≤ ((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c_pos := by
  obtain ⟨c_neg, hlow⟩ := allGenus_smooth_hyperelliptic_weilOfDiscs_numberField hg a hsq
  obtain ⟨c_pos, _, hup⟩ := allGenus_hyperelliptic_formalDivisorHeightLe_linear_upper_bound hg a
  refine ⟨c_neg, c_pos, fun x₀ y₀ hpt => ?_⟩
  let S := {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}
  have hne : S.Nonempty := ⟨_, hup x₀ y₀ hpt⟩
  have hbdd : BddBelow S :=
    ⟨(1 / 2 : ℝ) * Height.logHeight₁ x₀ - c_neg, fun h hh => by
      have := hlow x₀ y₀ hpt h hh
      linarith⟩
  refine ⟨hne, hbdd, ?_, ?_⟩
  · refine le_csInf hne fun h hh => ?_
    have := hlow x₀ y₀ hpt h hh
    linarith
  · exact csInf_le hbdd (hup x₀ y₀ hpt)

end

end TruthMines.AllGenusHyperellipticWeilOfDiscs
