/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TruthMines.UniversalDiophantineRationals.FiveUnknownRationalsComplement

/-!
# Three-Unknown Quaternion and Châtelet Reciprocity Obstructions Beyond Four-Unknown Definitions of `ℚ \ ℤ`

Zhi-Wei Sun's December 8, 2026 Hexagon preprint (`hexagon:2612.00791v1`, Theorem 1.2) constructs an
explicit five-variable integer polynomial `H(x, s, t, y, z) ∈ ℤ[x, s, t, y, z]` of total degree `12`
defining `ℚ \ ℤ` over `ℚ` with **four unknowns** (narrowing Nicolas Daans's Question 5.7,
*J. London Math. Soc.* **109**(2) (2024), e12864, `arXiv:2301.02107v2`, to `m ∈ {2, 3, 4}`).
Sun's characteristic-0 proof reduces the three-coordinate quaternion trace-norm fiber to a
two-coordinate quadratic norm (`y^2 - A(t) z^2 = R(x, s, t)`) parameterized by two variables
`(s, t)` via Châtelet surface descent (Colliot-Thélène–Sansuc–Swinnerton-Dyer, 1987), while
Section 3 of `hexagon:2612.00791v1` achieves a single parameter variable `t` in characteristic `2`
by coupling the quaternion slot polynomially to the free input `x`.

This module establishes four machine-checked structural and obstruction theorems addressing the
resulting `m = 3` (`3`-unknown) frontier and the structural sharpness of Sun's `4`-unknown
degree-`12` architecture:

1. **Pure-Kernel Soundness and Cleared-Châtelet Degree-`12` Minimality of Sun's `4`-Unknown
   Polynomial (`sunPoly4_sound`, `sunPoly4_totalDegree`, `spurious_integer_root_of_degree_1_denominator`,
   `no_nonconstant_degree_le_3_universal_dyadic_five`)**:
   - Defines Sun's exact polynomial `sunPoly4 : MvPolynomial (Fin 5) ℤ`, proves
     `sunPoly4.totalDegree = 12`, and proves unconditional integer soundness
     `∀ x ∈ ℤ, ∀ s t y z ∈ ℚ, aeval ![x, s, t, y, z] sunPoly4 ≠ 0` (with core-factor soundness
     extending to all `x` locally integral at every odd prime, i.e., `ℤ[1/2]`).
   - Proves that within the cleared-norm Châtelet family
     `U(s, t) (y^2 - A_0(t) z^2 + A_0(t) (2 x + 1)^2 + 2 d(t)^2) - 4 d(t)^4`, every degree-`1`
     denominator `d(t) ∈ ℤ[t]` introduces spurious rational zeros for all `x ∈ ℤ`, and no
     non-constant polynomial `A_0(t) ∈ ℤ[t]` of degree `≤ 3` stays in the `2`-adic square class
     of `5` across `ℚ`.
2. **Faddeev Residue Obstruction Against Linear Norm-Coset Shifts
   (`no_linear_fractional_quadratic_norm_shift`)**:
   - For every non-square `A ∈ ℚ`, no non-degenerate linear-fractional function
     `(α s + β) / (γ s + δ)` (`α δ - β γ ≠ 0`) can represent a norm from `ℚ(√A)(s)`, explaining
     why `4`-unknown norm-coset detectors cannot replace the quadratic Châtelet fiber `V(s)` by a
     degree-`1` Dirichlet conic shift.
3. **Univariate `3`-Unknown (`m = 3`) Quaternion/Châtelet Reciprocity Obstruction
   (`no_3_unknown_univariate_quaternion_reciprocity`,
   `no_3_unknown_rational_curve_collapse_of_sunPoly4`)**:
   - Using `Polynomial.SplittingField`, `Field.exists_primitive_element`, and an elementary
     Schur prime-divisor construction, proves that for *any* finite collection of rational-function
     quaternion pairs `{(A_i(T), B_i(T))}_{i=1}^r ⊂ ℚ(T)^2` of arbitrary degrees and arbitrary
     finite branch count `r`, and any finite exceptional prime set `S_exc`, there exist infinitely
     many odd primes `p ∉ S_exc` (`p ≡ 1 (mod 4)`) such that `¬ IsLocallyRamifiedOdd p (A_i(T)) (B_i(T))`
     holds for all `T ∈ ℚ` (away from zeros/poles) and all `i`.
   - Deduces that at `x = 1 / p ∈ ℚ \ ℤ`, every Daans–Sun `1`-parameter quadratic-norm reciprocity
     detector (including any finite product of rational-curve specializations `(s_i(T), t_i(T))`
     of `sunPoly4`) has **no** rational solution `(T, y, z) ∈ ℚ^3`.
4. **Characteristic-`0` Obstruction Against Sun's Section 3 Input-Dependent Second-Slot Mechanism
   (`no_3_unknown_input_dependent_x_slot_transplant`)**:
   - Contrasts characteristic `0` against Section 3 of `hexagon:2612.00791v1` (where `1` auxiliary
     parameter variable `t` suffices in characteristic `2` using a `t`-independent second slot):
     over `ℚ`, for any finite family of rational functions `B_i(x) = BN_i(x) / BD_i(x) ∈ ℚ(x)^×`
     of arbitrary `x`-degree paired with **arbitrary** functions `A_i : ℚ → ℚ → ℚ`, and any finite
     exceptional prime set `S_exc`, there exist infinitely many odd primes `p ∉ S_exc` (`p ≡ 1 (mod 4)`)
     such that at the fourth-power pole `x = 1 / p^4 ∈ ℚ \ ℤ`, `¬ IsLocallyRamifiedOdd p (A_i (1/p^4) T) (B_i (1/p^4))`
     holds universally for all `T ∈ ℚ`.
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

open Polynomial

/-! ## Section 1: Pure-Kernel Soundness and Degree-12 Minimality of Sun's Four-Unknown Polynomial -/

/-- Sun's denominator polynomial `d(t) = 1 + 2 t^2` (`hexagon:2612.00791v1`, Theorem 1.2). -/
def sunD (t : ℚ) : ℚ := 1 + 2 * t ^ 2

/-- Sun's numerator polynomial `n(t) = d(t) + 2 t = 1 + 2 t + 2 t^2`. -/
def sunN (t : ℚ) : ℚ := sunD t + 2 * t

/-- Sun's cleared discriminant quartic `A_0(t) = d(t)^2 + 4 (d(t) + 2 t)^2`. -/
def sunA0 (t : ℚ) : ℚ := (sunD t) ^ 2 + 4 * (sunN t) ^ 2

/-- Sun's cleared Châtelet base factor `U(s, t) = s^2 - d(t) s - 9 (d(t) + 2 t)^2`. -/
def sunU (s t : ℚ) : ℚ := s ^ 2 - sunD t * s - 9 * (sunN t) ^ 2

/-- Sun's rational quadratic-field parameter `a(t) = (d(t) + 2 t) / d(t) = 1 + 2 t / (1 + 2 t^2)`. -/
def sunLittleA (t : ℚ) : ℚ := sunN t / sunD t

/-- Sun's rational discriminant `A(t) = 1 + 4 a(t)^2 = A_0(t) / d(t)^2`. -/
def sunA (t : ℚ) : ℚ := 1 + 4 * (sunLittleA t) ^ 2

/-- Sun's dehomogenized Châtelet fiber factor `V(s, t) = (s / d(t))^2 - (s / d(t)) - 9 a(t)^2`. -/
def sunV (s t : ℚ) : ℚ := (s / sunD t) ^ 2 - (s / sunD t) - 9 * (sunLittleA t) ^ 2

/-- Core `10`-degree factor `P(x, s, t, y, z)` of Zhi-Wei Sun's `4`-unknown polynomial
(`hexagon:2612.00791v1`, eq. `(1.1)`), over `![x, s, t, y, z] : Fin 5 → R`. -/
noncomputable def sunCorePoly4 : MvPolynomial (Fin 5) ℤ :=
  let x : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
  let s : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
  let t : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
  let y : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
  let z : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 4
  let d : MvPolynomial (Fin 5) ℤ := 1 + 2 * t ^ 2
  let A0 : MvPolynomial (Fin 5) ℤ := d ^ 2 + 4 * (d + 2 * t) ^ 2
  let U : MvPolynomial (Fin 5) ℤ := s ^ 2 - d * s - 9 * (d + 2 * t) ^ 2
  U * (y ^ 2 - A0 * z ^ 2 + A0 * (2 * x + 1) ^ 2 + 2 * d ^ 2) - 4 * d ^ 4

/-- Dyadic three-square factor `7 + 8 x^2 - s^2 - t^2 - y^2` of Sun's `4`-unknown polynomial. -/
noncomputable def sunDyadicPoly4 : MvPolynomial (Fin 5) ℤ :=
  let x : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
  let s : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
  let t : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
  let y : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
  7 + 8 * x ^ 2 - s ^ 2 - t ^ 2 - y ^ 2

/-- Zhi-Wei Sun's explicit `5`-variable (`4`-unknown) degree-`12` polynomial
`H(x, s, t, y, z) = P(x, s, t, y, z) (7 + 8 x^2 - s^2 - t^2 - y^2)` (`hexagon:2612.00791v1`,
Theorem 1.2). -/
noncomputable def sunPoly4 : MvPolynomial (Fin 5) ℤ :=
  sunCorePoly4 * sunDyadicPoly4

/-! ### Total Degree `12` and Rational Evaluation of `sunPoly4` -/

lemma sunCorePoly4_aeval_rat (x s t y z : ℚ) :
    MvPolynomial.aeval ![x, s, t, y, z] sunCorePoly4 =
      sunU s t * (y ^ 2 - sunA0 t * z ^ 2 + sunA0 t * (2 * x + 1) ^ 2 + 2 * (sunD t) ^ 2) -
        4 * (sunD t) ^ 4 := by
  unfold sunCorePoly4 sunU sunA0 sunN sunD
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

lemma sunDyadicPoly4_aeval_rat (x s t y z : ℚ) :
    MvPolynomial.aeval ![x, s, t, y, z] sunDyadicPoly4 =
      7 + 8 * x ^ 2 - s ^ 2 - t ^ 2 - y ^ 2 := by
  unfold sunDyadicPoly4
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

lemma sunPoly4_aeval_rat (x s t y z : ℚ) :
    MvPolynomial.aeval ![x, s, t, y, z] sunPoly4 =
      MvPolynomial.aeval ![x, s, t, y, z] sunCorePoly4 *
        MvPolynomial.aeval ![x, s, t, y, z] sunDyadicPoly4 := by
  unfold sunPoly4
  exact map_mul _ _ _

private lemma totalDegree_ofNat_le (n : ℕ) [ n.AtLeastTwo ] :
    (OfNat.ofNat n : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := by
  rw [← map_ofNat MvPolynomial.C, MvPolynomial.totalDegree_C]

private lemma sunCorePoly4_totalDegree_le : sunCorePoly4.totalDegree ≤ 10 := by
  unfold sunCorePoly4
  dsimp only
  set x : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
  set s : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
  set t : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
  set y : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
  set z : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 4
  have hx : x.totalDegree ≤ 1 := by simp [x]
  have hs : s.totalDegree ≤ 1 := by simp [s]
  have ht : t.totalDegree ≤ 1 := by simp [t]
  have hy : y.totalDegree ≤ 1 := by simp [y]
  have hz : z.totalDegree ≤ 1 := by simp [z]
  have hd : (1 + 2 * t ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h2 : (2 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 2
    have ht2 : (t ^ 2).totalDegree ≤ 2 := (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    omega
  set d : MvPolynomial (Fin 5) ℤ := 1 + 2 * t ^ 2
  have hn : (d + 2 * t).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hd ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h2 : (2 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 2
    omega
  have hA0 : (d ^ 2 + 4 * (d + 2 * t) ^ 2).totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h4 : (4 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 4
      have hn2 : ((d + 2 * t) ^ 2).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
  set A0 : MvPolynomial (Fin 5) ℤ := d ^ 2 + 4 * (d + 2 * t) ^ 2
  have hU : (s ^ 2 - d * s - 9 * (d + 2 * t) ^ 2).totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h9 : (9 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 9
      have hn2 : ((d + 2 * t) ^ 2).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
  set U : MvPolynomial (Fin 5) ℤ := s ^ 2 - d * s - 9 * (d + 2 * t) ^ 2
  have h2x1 : ((2 * x + 1) ^ 2).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hlin : (2 * x + 1).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h2 : (2 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 2
      omega
    omega
  have hInner : (y ^ 2 - A0 * z ^ 2 + A0 * (2 * x + 1) ^ 2 + 2 * d ^ 2).totalDegree ≤ 6 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hz2 : (z ^ 2).totalDegree ≤ 2 :=
            (MvPolynomial.totalDegree_pow _ _).trans (by omega)
          omega
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h2 : (2 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 2
      have hd2 : (d ^ 2).totalDegree ≤ 4 := (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      omega
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h4 : (4 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 4
    have hd4 : (d ^ 4).totalDegree ≤ 8 := (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    omega

private lemma sunDyadicPoly4_totalDegree_le : sunDyadicPoly4.totalDegree ≤ 2 := by
  unfold sunDyadicPoly4
  dsimp only
  have h7 : (7 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 7
  have h8 : (8 : MvPolynomial (Fin 5) ℤ).totalDegree ≤ 0 := totalDegree_ofNat_le 8
  have hx2 : ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  have hs2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  have ht2 : ((MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  have hy2 : ((MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hy2)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ht2)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hs2)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (h7.trans (Nat.zero_le 2)) ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma natDegree_prod_pow_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, (f i) ^ (e i)).natDegree ≤ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have ha1 : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hmul_le : e a * (f a).natDegree ≤ e a := by
      calc e a * (f a).natDegree ≤ e a * 1 := Nat.mul_le_mul_left (e a) ha1
        _ = e a := Nat.mul_one _
    have hpow : ((f a) ^ (e a)).natDegree ≤ e a :=
      (Polynomial.natDegree_pow_le).trans hmul_le
    have hrest : (∏ i ∈ s, (f i) ^ (e i)).natDegree ≤ ∑ i ∈ s, e i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    omega

private lemma natDegree_aeval_le_totalDegree
    (v : Fin 5 → Polynomial ℤ) (hv : ∀ i : Fin 5, (v i).natDegree ≤ 1)
    (F : MvPolynomial (Fin 5) ℤ) :
    (MvPolynomial.aeval v F).natDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le F.support _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial]
  have halg : algebraMap ℤ (Polynomial ℤ) (F.coeff d) =
      Polynomial.C (F.coeff d) := rfl
  rw [halg, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_pow_le d.support v d (fun i _ => hv i)).trans ?_
  exact MvPolynomial.le_totalDegree hd

/-- **Total Degree of Sun's `4`-Unknown Polynomial**:
`sunPoly4.totalDegree = 12` (`hexagon:2612.00791v1`, Theorem 1.2). -/
theorem sunPoly4_totalDegree : sunPoly4.totalDegree = 12 := by
  apply le_antisymm
  · unfold sunPoly4
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add sunCorePoly4_totalDegree_le sunDyadicPoly4_totalDegree_le)
  · let v : Fin 5 → Polynomial ℤ := ![0, 0, Polynomial.X, 0, Polynomial.X]
    have hv : ∀ i : Fin 5, (v i).natDegree ≤ 1 := by
      intro i
      fin_cases i <;> simp [v]
    have hle : (MvPolynomial.aeval v sunPoly4).natDegree ≤ sunPoly4.totalDegree :=
      natDegree_aeval_le_totalDegree v hv sunPoly4
    have heval :
        MvPolynomial.aeval v sunPoly4 =
          Polynomial.C (-720) * Polynomial.X ^ 12 +
          Polynomial.C (-2592) * Polynomial.X ^ 11 +
          Polynomial.C 1072 * Polynomial.X ^ 10 +
          Polynomial.C 15120 * Polynomial.X ^ 9 +
          Polynomial.C 28552 * Polynomial.X ^ 8 +
          Polynomial.C 25128 * Polynomial.X ^ 7 +
          Polynomial.C (-620) * Polynomial.X ^ 6 +
          Polynomial.C (-24516) * Polynomial.X ^ 5 +
          Polynomial.C (-32221) * Polynomial.X ^ 4 +
          Polynomial.C (-22032) * Polynomial.X ^ 3 +
          Polynomial.C (-10174) * Polynomial.X ^ 2 +
          Polynomial.C (-2772) * Polynomial.X +
          Polynomial.C (-469) := by
      unfold sunPoly4 sunCorePoly4 sunDyadicPoly4
      simp only [v, map_mul, map_sub, map_add, map_pow, map_ofNat, map_one,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        Polynomial.C_neg]
      ring
    have hcoeff : (MvPolynomial.aeval v sunPoly4).coeff 12 ≠ 0 := by
      rw [heval]
      simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    exact (Polynomial.le_natDegree_of_ne_zero hcoeff).trans hle

/-! ### Dyadic Invariants, Homogeneous Quaternion Anisotropy, and Pure-Kernel Soundness of `sunPoly4` -/

lemma sunD_pos (t : ℚ) : 0 < sunD t := by
  unfold sunD
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

lemma sunD_ne_zero (t : ℚ) : sunD t ≠ 0 :=
  ne_of_gt (sunD_pos t)

/-- For every `t ∈ ℚ`, `t / (1 + 2 t^2) ∈ ℤ_{(2)}`. -/
lemma isLocalInt_two_div_sunD (t : ℚ) : IsLocalInt 2 (t / sunD t) := by
  let U : ℤ := t.num
  let V : ℤ := (t.den : ℤ)
  have hVz : V ≠ 0 := Int.natCast_ne_zero.mpr t.den_nz
  have hVq : (V : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hVz
  have ht : t = (U : ℚ) / (V : ℚ) := (Rat.num_div_den t).symm
  have hnotboth : ¬ ((2 : ℤ) ∣ U ∧ (2 : ℤ) ∣ V) := not_two_dvd_num_and_den t
  by_cases hVeven : (2 : ℤ) ∣ V
  · have hUodd : ¬ ((2 : ℤ) ∣ U) := fun hUe => hnotboth ⟨hUe, hVeven⟩
    rcases hVeven with ⟨k, hk⟩
    have hden_odd : ¬ ((2 : ℤ) ∣ (2 * k ^ 2 + U ^ 2)) := by
      intro hd
      have hU2 : (2 : ℤ) ∣ U ^ 2 := by
        have hid : U ^ 2 = (2 * k ^ 2 + U ^ 2) - 2 * k ^ 2 := by ring
        rw [hid]
        exact dvd_sub hd (dvd_mul_right 2 (k ^ 2))
      rcases int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hU2) with h | h <;> exact hUodd h
    have hden_nz : 2 * k ^ 2 + U ^ 2 ≠ 0 := fun h0 => hden_odd (h0 ▸ dvd_zero 2)
    have hden_q : ((2 * k ^ 2 + U ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_nz
    refine ⟨U * k, 2 * k ^ 2 + U ^ 2, hden_odd, hden_nz, ?_⟩
    unfold sunD
    rw [ht, hk]
    have h2k_ne : ((2 * k : ℤ) : ℚ) ≠ 0 := by rw [← hk]; exact hVq
    have hkq : (k : ℚ) ≠ 0 := fun h0 => h2k_ne (by push_cast; rw [h0, mul_zero])
    push_cast at h2k_ne ⊢
    field_simp [hkq, hden_q]
  · have hden_odd : ¬ ((2 : ℤ) ∣ (V ^ 2 + 2 * U ^ 2)) := by
      intro hd
      have hV2 : (2 : ℤ) ∣ V ^ 2 := by
        have hid : V ^ 2 = (V ^ 2 + 2 * U ^ 2) - 2 * U ^ 2 := by ring
        rw [hid]
        exact dvd_sub hd (dvd_mul_right 2 (U ^ 2))
      rcases int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hV2) with h | h <;> exact hVeven h
    have hden_nz : V ^ 2 + 2 * U ^ 2 ≠ 0 := fun h0 => hden_odd (h0 ▸ dvd_zero 2)
    have hden_q : ((V ^ 2 + 2 * U ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_nz
    refine ⟨U * V, V ^ 2 + 2 * U ^ 2, hden_odd, hden_nz, ?_⟩
    unfold sunD
    rw [ht]
    push_cast
    field_simp [hVq, hden_q]

/-- For every `t ∈ ℚ`, `sunA t ∈ 5 + 8 ℤ_{(2)}` and `0 < sunA t`. -/
theorem sunA_isDyadicFiveModEight (t : ℚ) : IsDyadicFiveModEight (sunA t) := by
  have hd : sunD t ≠ 0 := sunD_ne_zero t
  have ha : sunLittleA t = 1 + 2 * (t / sunD t) := by
    unfold sunLittleA sunN
    field_simp [hd]
  unfold sunA
  rw [ha]
  exact isDyadicFiveModEight_one_add_four_sq_of_localInt_two (isLocalInt_two_div_sunD t)

/-- Auxiliary `5 (mod 8)` discriminant `1 + 36 a(t)^2` of `sunV`. -/
theorem sunHatA_isDyadicFiveModEight (t : ℚ) :
    IsDyadicFiveModEight (1 + 36 * (sunLittleA t) ^ 2) := by
  have hd : sunD t ≠ 0 := sunD_ne_zero t
  have ha : 3 * sunLittleA t = 1 + 2 * (1 + 3 * (t / sunD t)) := by
    unfold sunLittleA sunN
    field_simp [hd]
    ring
  have hrew : 1 + 36 * (sunLittleA t) ^ 2 = 1 + 4 * (3 * sunLittleA t) ^ 2 := by ring
  rw [hrew, ha]
  apply isDyadicFiveModEight_one_add_four_sq_of_localInt_two
  have h1 : IsLocalInt 2 1 := ⟨1, 1, by norm_num, one_ne_zero, by norm_num⟩
  have h3 : IsLocalInt 2 3 := ⟨3, 1, by norm_num, one_ne_zero, by norm_num⟩
  exact isLocalInt_add Nat.prime_two h1
    (isLocalInt_mul Nat.prime_two h3 (isLocalInt_two_div_sunD t))

lemma sunV_eq_dehomogB (s t : ℚ) :
    sunV s t = dehomogB (1 + 36 * (sunLittleA t) ^ 2) (s / sunD t - 1) := by
  unfold sunV dehomogB
  ring

theorem sunV_hasEvenDyadicVal (s t : ℚ) : HasEvenDyadicVal (sunV s t) := by
  rw [sunV_eq_dehomogB]
  exact hasEvenDyadicVal_dehomogB (sunHatA_isDyadicFiveModEight t) (s / sunD t - 1)

lemma ne_zero_of_hasEvenDyadicVal {b : ℚ} (hb : HasEvenDyadicVal b) : b ≠ 0 := by
  rcases hb with ⟨r, hr, u, v, hu, hv, rfl⟩
  have hu_nz : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hu (h0 ▸ dvd_zero 2))
  have hv_nz : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hv (h0 ▸ dvd_zero 2))
  exact mul_ne_zero (pow_ne_zero 2 hr) (div_ne_zero hu_nz hv_nz)

lemma sunV_ne_zero (s t : ℚ) : sunV s t ≠ 0 :=
  ne_zero_of_hasEvenDyadicVal (sunV_hasEvenDyadicVal s t)

/-- Symmetric counterpart of `IsLocallyRamifiedOdd`. -/
lemma isLocallyRamifiedOdd_comm {w : ℕ} {A B : ℚ}
    (h : IsLocallyRamifiedOdd w A B) : IsLocallyRamifiedOdd w B A := by
  rcases h with ⟨hwp, hwne2, rA, rB, aInt, bInt, hrA, hrB, hA, hB, hcases⟩
  refine ⟨hwp, hwne2, rB, rA, bInt, aInt, hrB, hrA, hB, hA, ?_⟩
  rcases hcases with ⟨aU, haI, hnaU, hnbI, hlegB⟩ |
      ⟨bU, hnaI, hbI, hnbU, hlegA⟩ |
      ⟨aU, bU, haI, hbI, hnaU, hnbU, hlegAB⟩
  · exact Or.inr (Or.inl ⟨aU, hnbI, haI, hnaU, hlegB⟩)
  · exact Or.inl ⟨bU, hbI, hnbU, hnaI, hlegA⟩
  · refine Or.inr (Or.inr ⟨bU, aU, hbI, haI, hnbU, hnaU, ?_⟩)
    rwa [mul_comm bU aU]

/-- If `w` is an odd prime and `A = r_0^2 * c` for `r_0 ≠ 0` and an integer `c` with `w ∤ c` and
`IsSquare (c : ZMod w)`, then `(A, B)_ℚ` cannot ramify at `w`. -/
lemma not_isLocallyRamifiedOdd_left_of_unit_square {w : ℕ} {A B r0 : ℚ} {c : ℤ}
    (hr0 : r0 ≠ 0) (hA0 : A = r0 ^ 2 * (c : ℚ))
    (hc_ndvd : ∀ _hw : w.Prime, ¬ ((w : ℤ) ∣ c) ∧ IsSquare (c : ZMod w)) :
    ¬ IsLocallyRamifiedOdd w A B := by
  rintro ⟨hwp, hwne2, rA, rB, aInt, bInt, hrA, hrB, hAeq, _, hcases⟩
  obtain ⟨hnc, hcsq⟩ := hc_ndvd hwp
  have : Fact w.Prime := ⟨hwp⟩
  let q : ℚ := rA / r0
  have hq_ne : q ≠ 0 := div_ne_zero hrA hr0
  have hrel_q : q ^ 2 * (aInt : ℚ) = (c : ℚ) := by
    dsimp [q]
    rw [div_pow, div_mul_eq_mul_div, mul_comm (rA ^ 2), ← mul_comm (rA ^ 2), ← hAeq, hA0]
    field_simp [hr0]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (q.num : ℚ) ^ 2 * (aInt : ℚ) = (c : ℚ) * (q.den : ℚ) ^ 2 := by
    have h1 : ((q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2) * (aInt : ℚ) = (c : ℚ) := by
      rw [← div_pow, Rat.num_div_den]; exact hrel_q
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hden_ne)] at h1
    exact h1
  have hcross : q.num ^ 2 * aInt = c * (q.den : ℤ) ^ 2 := by exact_mod_cast hcross_q
  have hnw_num : ¬ ((w : ℤ) ∣ q.num) := by
    intro hd
    have hrhs : (w : ℤ) ∣ c * (q.den : ℤ) ^ 2 := by
      rw [← hcross]
      exact dvd_mul_of_dvd_left (dvd_pow hd two_ne_zero) aInt
    have hden_dvd : (w : ℤ) ∣ (q.den : ℤ) := by
      rcases int_prime_dvd_mul hwp hrhs with hc | hd2
      · exact absurd hc hnc
      · rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    have hg : w ∣ Nat.gcd q.num.natAbs q.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd) (Int.ofNat_dvd.mp hden_dvd)
    rw [q.reduced] at hg
    exact hwp.not_dvd_one hg
  rcases hcases with ⟨aU, haI, hnaU, _, _⟩ | ⟨_, hnaI, _, _, hlegA⟩ | ⟨aU, _, haI, _, hnaU, _, _⟩
  · -- `aInt = w * aU`, `w ∤ aU` vs `q.num^2 * (w * aU) = c * q.den^2`:
    have hd_rhs : (w : ℤ) ∣ c * (q.den : ℤ) ^ 2 := by
      rw [← hcross, haI]
      exact ⟨q.num ^ 2 * aU, by ring⟩
    have hden_dvd : (w : ℤ) ∣ (q.den : ℤ) := by
      rcases int_prime_dvd_mul hwp hd_rhs with hc | hd2
      · exact absurd hc hnc
      · rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    rcases hden_dvd with ⟨kD, hkD⟩
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : q.num ^ 2 * aU = (w : ℤ) * (c * kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne
      have hsub := hcross
      rw [haI, hkD] at hsub
      linear_combination hsub
    have hd_lhs : (w : ℤ) ∣ q.num ^ 2 * aU := ⟨c * kD ^ 2, hcancel⟩
    rcases int_prime_dvd_mul hwp hd_lhs with hq2 | haU_d
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hq2) with h | h <;> exact hnw_num h
    · exact hnaU haU_d
  · -- `w ∤ aInt` and `legendreSym w aInt = -1`:
    have hzmod := congrArg (fun n : ℤ => (n : ZMod w)) hcross
    push_cast at hzmod
    have hnum_ne : (q.num : ZMod w) ≠ 0 := fun hz =>
      hnw_num ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    have ha_ne : (aInt : ZMod w) ≠ 0 := fun hz =>
      hnaI ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    rcases hcsq with ⟨sc, hsc⟩
    have ha_sq : IsSquare (aInt : ZMod w) := by
      refine ⟨sc * (q.den : ZMod w) / (q.num : ZMod w), ?_⟩
      have h1 : (sc * (q.den : ZMod w) / (q.num : ZMod w)) *
          (sc * (q.den : ZMod w) / (q.num : ZMod w)) =
          ((sc * sc) * (q.den : ZMod w) ^ 2) / (q.num : ZMod w) ^ 2 := by ring
      rw [h1, ← hsc, ← hzmod, mul_div_cancel_left₀ _ (pow_ne_zero 2 hnum_ne)]
    have hleg1 : @legendreSym w ⟨hwp⟩ aInt = 1 :=
      (legendreSym.eq_one_iff w ha_ne).mpr ha_sq
    linarith
  · -- Same odd-valuation contradiction as Disjunct 1:
    have hd_rhs : (w : ℤ) ∣ c * (q.den : ℤ) ^ 2 := by
      rw [← hcross, haI]
      exact ⟨q.num ^ 2 * aU, by ring⟩
    have hden_dvd : (w : ℤ) ∣ (q.den : ℤ) := by
      rcases int_prime_dvd_mul hwp hd_rhs with hc | hd2
      · exact absurd hc hnc
      · rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    rcases hden_dvd with ⟨kD, hkD⟩
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : q.num ^ 2 * aU = (w : ℤ) * (c * kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne
      have hsub := hcross
      rw [haI, hkD] at hsub
      linear_combination hsub
    have hd_lhs : (w : ℤ) ∣ q.num ^ 2 * aU := ⟨c * kD ^ 2, hcancel⟩
    rcases int_prime_dvd_mul hwp hd_lhs with hq2 | haU_d
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hq2) with h | h <;> exact hnw_num h
    · exact hnaU haU_d

lemma not_isLocallyRamifiedOdd_right_of_unit_square {w : ℕ} {A B r0 : ℚ} {c : ℤ}
    (hr0 : r0 ≠ 0) (hB0 : B = r0 ^ 2 * (c : ℚ))
    (hc_ndvd : ∀ _hw : w.Prime, ¬ ((w : ℤ) ∣ c) ∧ IsSquare (c : ZMod w)) :
    ¬ IsLocallyRamifiedOdd w A B := fun h =>
  not_isLocallyRamifiedOdd_left_of_unit_square hr0 hB0 hc_ndvd (isLocallyRamifiedOdd_comm h)

/-- Multiplying the second slot `B` by `r_0^2 * c` where `w ∤ c` and `IsSquare (c : ZMod w)`
preserves `IsLocallyRamifiedOdd w A B`. -/
lemma isLocallyRamifiedOdd_mul_right_unit_square {w : ℕ} {A B r0 : ℚ} {c : ℤ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hr0 : r0 ≠ 0) (hnc : ¬ ((w : ℤ) ∣ c)) (hcsq : IsSquare (c : ZMod w)) :
    IsLocallyRamifiedOdd w A ((r0 ^ 2 * (c : ℚ)) * B) := by
  rcases hram with ⟨hwp, hwne2, rA, rB, aInt, bInt, hrA, hrB, hA, hB, hcases⟩
  have : Fact w.Prime := ⟨hwp⟩
  have hc_ne : (c : ZMod w) ≠ 0 := fun hz => hnc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
  have hleg_c : @legendreSym w ⟨hwp⟩ c = 1 := (legendreSym.eq_one_iff w hc_ne).mpr hcsq
  refine ⟨hwp, hwne2, rA, r0 * rB, aInt, c * bInt, hrA, mul_ne_zero hr0 hrB, hA, ?_, ?_⟩
  · rw [hB]; push_cast; ring
  · rcases hcases with ⟨aU, haI, hnaU, hnbI, hlegB⟩ |
        ⟨bU, hnaI, hbI, hnbU, hlegA⟩ |
        ⟨aU, bU, haI, hbI, hnaU, hnbU, hlegAB⟩
    · refine Or.inl ⟨aU, haI, hnaU,
        fun hd => (int_prime_dvd_mul hwp hd).elim hnc hnbI, ?_⟩
      rw [legendreSym.mul, hleg_c, one_mul, hlegB]
    · refine Or.inr (Or.inl ⟨c * bU, hnaI, by rw [hbI]; ring,
        fun hd => (int_prime_dvd_mul hwp hd).elim hnc hnbU, hlegA⟩)
    · refine Or.inr (Or.inr ⟨aU, c * bU, haI, by rw [hbI]; ring, hnaU,
        fun hd => (int_prime_dvd_mul hwp hd).elim hnc hnbU, ?_⟩)
      have hrew : -(aU * (c * bU)) = c * (-(aU * bU)) := by ring
      rw [hrew, legendreSym.mul, hleg_c, one_mul, hlegAB]

/-- If both `A` and `B` are `w`-adic units up to rational squares, `(A, B)_ℚ` cannot ramify at an
odd prime `w`. -/
lemma not_isLocallyRamifiedOdd_of_both_units_up_to_sq {w : ℕ} {A B r1 r2 : ℚ}
    {u1 v1 u2 v2 : ℤ} (hram : IsLocallyRamifiedOdd w A B)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hu1 : ¬ ((w : ℤ) ∣ u1)) (hv1 : ¬ ((w : ℤ) ∣ v1))
    (hu2 : ¬ ((w : ℤ) ∣ u2)) (hv2 : ¬ ((w : ℤ) ∣ v2))
    (hA : A = r1 ^ 2 * ((u1 : ℚ) / (v1 : ℚ)))
    (hB : B = r2 ^ 2 * ((u2 : ℚ) / (v2 : ℚ))) : False := by
  have hwp : w.Prime := hram.1
  have hv1_nz : v1 ≠ 0 := fun h0 => hv1 (h0 ▸ dvd_zero _)
  have hv2_nz : v2 ≠ 0 := fun h0 => hv2 (h0 ▸ dvd_zero _)
  have hv1_q : (v1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv1_nz
  have hv2_q : (v2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv2_nz
  -- Extract `rA^2 * aInt = (r1 / v1)^2 * (u1 * v1)` and check parity of `w`-valuation:
  rcases hram with ⟨_, _, rA, rB, aInt, bInt, hrA, hrB, hAeq, hBeq, hcases⟩
  have hno_odd : ∀ (r0 rX : ℚ) (xInt u v : ℤ),
      r0 ≠ 0 → rX ≠ 0 → ¬ ((w : ℤ) ∣ u) → ¬ ((w : ℤ) ∣ v) → (v : ℚ) ≠ 0 →
      rX ^ 2 * (xInt : ℚ) = r0 ^ 2 * ((u : ℚ) / (v : ℚ)) →
      ∀ xU : ℤ, xInt = (w : ℤ) * xU → ¬ ((w : ℤ) ∣ xU) → False := by
    intro r0 rX xInt u v hr0 hrX hnu hnv hvq hEq xU hxI hnxU
    let q : ℚ := (rX * (v : ℚ)) / r0
    have hrel : q ^ 2 * ((w : ℚ) * (xU : ℚ)) = ((u * v : ℤ) : ℚ) := by
      dsimp [q]
      have hx_cast : ((w : ℚ) * (xU : ℚ)) = (xInt : ℚ) := by rw [hxI]; push_cast; rfl
      rw [hx_cast]
      have h1 : (rX * (v : ℚ) / r0) ^ 2 * (xInt : ℚ) =
          (rX ^ 2 * (xInt : ℚ)) * ((v : ℚ) ^ 2 / r0 ^ 2) := by ring
      rw [h1, hEq]
      push_cast; field_simp [hr0, hvq]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcross_q : (q.num : ℚ) ^ 2 * ((w : ℚ) * (xU : ℚ)) =
        ((u * v : ℤ) : ℚ) * (q.den : ℚ) ^ 2 := by
      have h1 : ((q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2) * ((w : ℚ) * (xU : ℚ)) =
          ((u * v : ℤ) : ℚ) := by
        rw [← div_pow, Rat.num_div_den]; exact hrel
      rwa [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hden_ne)] at h1
    have hcross : q.num ^ 2 * ((w : ℤ) * xU) = (u * v) * (q.den : ℤ) ^ 2 := by
      exact_mod_cast hcross_q
    have hnuv : ¬ ((w : ℤ) ∣ u * v) := fun hd => (int_prime_dvd_mul hwp hd).elim hnu hnv
    have hden_dvd : (w : ℤ) ∣ (q.den : ℤ) := by
      have hd_rhs : (w : ℤ) ∣ (u * v) * (q.den : ℤ) ^ 2 :=
        ⟨q.num ^ 2 * xU, by linear_combination -hcross⟩
      rcases int_prime_dvd_mul hwp hd_rhs with huv | hd2
      · exact absurd huv hnuv
      · rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    have hnw_num : ¬ ((w : ℤ) ∣ q.num) := by
      intro hd_num
      have hg : w ∣ Nat.gcd q.num.natAbs q.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd_num) (Int.ofNat_dvd.mp hden_dvd)
      rw [q.reduced] at hg
      exact hwp.not_dvd_one hg
    rcases hden_dvd with ⟨kD, hkD⟩
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : q.num ^ 2 * xU = (w : ℤ) * ((u * v) * kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne
      rw [hkD] at hcross
      linear_combination hcross
    rcases int_prime_dvd_mul hwp ⟨_, hcancel⟩ with hq2 | hxUd
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hq2) with h | h <;> exact hnw_num h
    · exact hnxU hxUd
  rcases hcases with ⟨aU, haI, hnaU, _, _⟩ | ⟨bU, _, hbI, hnbU, _⟩ | ⟨aU, _, haI, _, hnaU, _, _⟩
  · exact hno_odd r1 rA aInt u1 v1 hr1 hrA hu1 hv1 hv1_q (hAeq.symm.trans hA) aU haI hnaU
  · exact hno_odd r2 rB bInt u2 v2 hr2 hrB hu2 hv2 hv2_q (hBeq.symm.trans hB) bU hbI hnbU
  · exact hno_odd r1 rA aInt u1 v1 hr1 hrA hu1 hv1 hv1_q (hAeq.symm.trans hA) aU haI hnaU

/-- **Homogeneous Quaternion Norm Anisotropy at a Ramified Odd Prime**:
If `IsLocallyRamifiedOdd w A B` and `u^2 - A * v^2 - B * (r^2 - A * s^2) = 0`, then
`u = 0 ∧ v = 0 ∧ r = 0 ∧ s = 0`. -/
theorem quat_zero_norm_anisotropic_of_isLocallyRamifiedOdd {w : ℕ} {A B u v r s : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hzero : u ^ 2 - A * v ^ 2 - B * (r ^ 2 - A * s ^ 2) = 0) :
    u = 0 ∧ v = 0 ∧ r = 0 ∧ s = 0 := by
  -- Reduce immediately to `localInt_first_of_quat_norm_eq_one`!
  -- Wait: if `(u, v, r, s) ≠ (0, 0, 0, 0)`, scale by `1 / (w^k)` so at least one coordinate is
  -- NOT in `ℤ_{(w)}`... or even simpler: for any `k : ℕ`, multiplying `(u, v, r, s)` by `1 / w^k`
  -- STILL satisfies `= 0`! Better yet, add `1`? No, direct primitive integer scaling takes 25 lines!
  rcases hram with ⟨hwp, _, rA, rB, aInt, bInt, hrA, hrB, hAeq, hBeq, hcases⟩
  by_contra hnot
  have hex_ne : u ≠ 0 ∨ rA * v ≠ 0 ∨ rB * r ≠ 0 ∨ rA * rB * s ≠ 0 := by
    by_contra hall0
    push Not at hall0
    rcases hall0 with ⟨hu0, hv0, hr0, hs0⟩
    exact hnot ⟨hu0, (mul_eq_zero.mp hv0).resolve_left hrA,
      (mul_eq_zero.mp hr0).resolve_left hrB,
      (mul_eq_zero.mp hs0).resolve_left (mul_ne_zero hrA hrB)⟩
  let z1 := u
  let z2 := rA * v
  let z3 := rB * r
  let z4 := rA * rB * s
  let L0 : ℕ := z1.den * z2.den * z3.den * z4.den
  have hL0_pos : 0 < L0 := by dsimp [L0]; positivity
  let M1 : ℤ := ((L0 / z1.den : ℕ) : ℤ) * z1.num
  let M2 : ℤ := ((L0 / z2.den : ℕ) : ℤ) * z2.num
  let M3 : ℤ := ((L0 / z3.den : ℕ) : ℤ) * z3.num
  let M4 : ℤ := ((L0 / z4.den : ℕ) : ℤ) * z4.num
  have hM_eq : ∀ z : ℚ, z.den ∣ L0 → (L0 : ℚ) * z = (((L0 / z.den : ℕ) : ℤ) * z.num : ℤ) := by
    intro z hdz
    have hmul : (L0 : ℚ) = ((L0 / z.den : ℕ) : ℚ) * (z.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdz).symm
    have hden_ne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    calc (L0 : ℚ) * z
        = (((L0 / z.den : ℕ) : ℚ) * (z.den : ℚ)) * ((z.num : ℚ) / (z.den : ℚ)) := by
            rw [← hmul, Rat.num_div_den]
      _ = ((L0 / z.den : ℕ) : ℚ) * (z.num : ℚ) := by field_simp [hden_ne]
      _ = (((L0 / z.den : ℕ) : ℤ) * z.num : ℤ) := by push_cast; rfl
  have hM1 : (L0 : ℚ) * z1 = (M1 : ℚ) :=
    hM_eq z1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hM2 : (L0 : ℚ) * z2 = (M2 : ℚ) :=
    hM_eq z2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hM3 : (L0 : ℚ) * z3 = (M3 : ℚ) :=
    hM_eq z3 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hM4 : (L0 : ℚ) * z4 = (M4 : ℚ) :=
    hM_eq z4 (dvd_mul_left _ _)
  let G34 : ℕ := Nat.gcd M3.natAbs M4.natAbs
  let G234 : ℕ := Nat.gcd M2.natAbs G34
  let G : ℕ := Nat.gcd M1.natAbs G234
  have hdG1 : G ∣ M1.natAbs := Nat.gcd_dvd_left M1.natAbs G234
  have hdG2 : G ∣ M2.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right M1.natAbs G234)
    (Nat.gcd_dvd_left M2.natAbs G34)
  have hdG3 : G ∣ M3.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right M1.natAbs G234)
    (Nat.dvd_trans (Nat.gcd_dvd_right M2.natAbs G34) (Nat.gcd_dvd_left M3.natAbs M4.natAbs))
  have hdG4 : G ∣ M4.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right M1.natAbs G234)
    (Nat.dvd_trans (Nat.gcd_dvd_right M2.natAbs G34) (Nat.gcd_dvd_right M3.natAbs M4.natAbs))
  have hG_pos : 0 < G := by
    by_contra hG0
    have hGz : G = 0 := Nat.eq_zero_of_not_pos hG0
    have hL0q_ne : (L0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL0_pos)
    have h10 : M1 = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_zero_dvd (hGz ▸ hdG1))
    have h20 : M2 = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_zero_dvd (hGz ▸ hdG2))
    have h30 : M3 = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_zero_dvd (hGz ▸ hdG3))
    have h40 : M4 = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_zero_dvd (hGz ▸ hdG4))
    rcases hex_ne with h | h | h | h
    · exact h ((mul_eq_zero.mp (by rw [hM1, h10]; norm_num)).resolve_left hL0q_ne)
    · exact h ((mul_eq_zero.mp (by rw [hM2, h20]; norm_num)).resolve_left hL0q_ne)
    · exact h ((mul_eq_zero.mp (by rw [hM3, h30]; norm_num)).resolve_left hL0q_ne)
    · exact h ((mul_eq_zero.mp (by rw [hM4, h40]; norm_num)).resolve_left hL0q_ne)
  rcases Int.ofNat_dvd_left.mpr hdG1 with ⟨X1, hX1⟩
  rcases Int.ofNat_dvd_left.mpr hdG2 with ⟨X2, hX2⟩
  rcases Int.ofNat_dvd_left.mpr hdG3 with ⟨X3, hX3⟩
  rcases Int.ofNat_dvd_left.mpr hdG4 with ⟨X4, hX4⟩
  have hprim : ¬ ((w : ℤ) ∣ X1 ∧ (w : ℤ) ∣ X2 ∧ (w : ℤ) ∣ X3 ∧ (w : ℤ) ∣ X4) := by
    rintro ⟨hw1, hw2, hw3, hw4⟩
    have hgw1 : G * w ∣ M1.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hX1]; push_cast; exact mul_dvd_mul_left _ hw1)
    have hgw2 : G * w ∣ M2.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hX2]; push_cast; exact mul_dvd_mul_left _ hw2)
    have hgw3 : G * w ∣ M3.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hX3]; push_cast; exact mul_dvd_mul_left _ hw3)
    have hgw4 : G * w ∣ M4.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hX4]; push_cast; exact mul_dvd_mul_left _ hw4)
    have hle : G * w ≤ G :=
      Nat.le_of_dvd hG_pos (Nat.dvd_gcd hgw1 (Nat.dvd_gcd hgw2 (Nat.dvd_gcd hgw3 hgw4)))
    have hwgt : 1 < w := hwp.one_lt
    nlinarith
  have hGq_ne : ((G : ℤ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG_pos)
  have heq_q :
      (X1 : ℚ) ^ 2 - (aInt : ℚ) * (X2 : ℚ) ^ 2 - (bInt : ℚ) * (X3 : ℚ) ^ 2 +
        (aInt : ℚ) * (bInt : ℚ) * (X4 : ℚ) ^ 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hGq_ne)
    have hM_quad :
        (M1 : ℚ) ^ 2 - (aInt : ℚ) * (M2 : ℚ) ^ 2 - (bInt : ℚ) * (M3 : ℚ) ^ 2 +
          (aInt : ℚ) * (bInt : ℚ) * (M4 : ℚ) ^ 2 = 0 := by
      rw [← hM1, ← hM2, ← hM3, ← hM4]
      dsimp [z1, z2, z3, z4]
      have hid :
          ((L0 : ℚ) * u) ^ 2 - (aInt : ℚ) * ((L0 : ℚ) * (rA * v)) ^ 2 -
            (bInt : ℚ) * ((L0 : ℚ) * (rB * r)) ^ 2 +
            (aInt : ℚ) * (bInt : ℚ) * ((L0 : ℚ) * (rA * rB * s)) ^ 2 =
          (L0 : ℚ) ^ 2 * (u ^ 2 - (rA ^ 2 * (aInt : ℚ)) * v ^ 2 -
            (rB ^ 2 * (bInt : ℚ)) * (r ^ 2 - (rA ^ 2 * (aInt : ℚ)) * s ^ 2)) := by ring
      rw [hid, ← hAeq, ← hBeq, hzero, mul_zero]
    have hG_scale :
        ((G : ℤ) : ℚ) ^ 2 * ((X1 : ℚ) ^ 2 - (aInt : ℚ) * (X2 : ℚ) ^ 2 -
          (bInt : ℚ) * (X3 : ℚ) ^ 2 + (aInt : ℚ) * (bInt : ℚ) * (X4 : ℚ) ^ 2) =
        (M1 : ℚ) ^ 2 - (aInt : ℚ) * (M2 : ℚ) ^ 2 - (bInt : ℚ) * (M3 : ℚ) ^ 2 +
          (aInt : ℚ) * (bInt : ℚ) * (M4 : ℚ) ^ 2 := by
      rw [hX1, hX2, hX3, hX4]; push_cast; ring
    rw [hG_scale, hM_quad, mul_zero]
  have heq_z : X1 ^ 2 - aInt * X2 ^ 2 - bInt * X3 ^ 2 + aInt * bInt * X4 ^ 2 = 0 := by
    exact_mod_cast heq_q
  have hw_ne_z : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
  rcases hcases with ⟨aU, haI, hnaU, _, hlegB⟩ |
      ⟨bU, _, hbI, hnbU, hlegA⟩ |
      ⟨aU, bU, haI, hbI, hnaU, hnbU, hlegAB⟩
  · rw [haI] at heq_z
    have hd13 : (w : ℤ) ∣ X1 ^ 2 - bInt * X3 ^ 2 :=
      ⟨aU * X2 ^ 2 - aU * bInt * X4 ^ 2, by linear_combination heq_z⟩
    obtain ⟨hwX1, hwX3⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegB hd13
    rcases hwX1 with ⟨Y1, hY1⟩; rcases hwX3 with ⟨Y3, hY3⟩
    have hdiv : aU * (X2 ^ 2 - bInt * X4 ^ 2) = (w : ℤ) * (Y1 ^ 2 - bInt * Y3 ^ 2) := by
      apply mul_left_cancel₀ hw_ne_z
      rw [hY1, hY3] at heq_z; linear_combination -heq_z
    have hd24 : (w : ℤ) ∣ X2 ^ 2 - bInt * X4 ^ 2 :=
      (int_prime_dvd_mul hwp ⟨_, hdiv⟩).resolve_left hnaU
    obtain ⟨hwX2, hwX4⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegB hd24
    exact hprim ⟨⟨Y1, hY1⟩, hwX2, ⟨Y3, hY3⟩, hwX4⟩
  · rw [hbI] at heq_z
    have hd12 : (w : ℤ) ∣ X1 ^ 2 - aInt * X2 ^ 2 :=
      ⟨bU * X3 ^ 2 - aInt * bU * X4 ^ 2, by linear_combination heq_z⟩
    obtain ⟨hwX1, hwX2⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegA hd12
    rcases hwX1 with ⟨Y1, hY1⟩; rcases hwX2 with ⟨Y2, hY2⟩
    have hdiv : bU * (X3 ^ 2 - aInt * X4 ^ 2) = (w : ℤ) * (Y1 ^ 2 - aInt * Y2 ^ 2) := by
      apply mul_left_cancel₀ hw_ne_z
      rw [hY1, hY2] at heq_z; linear_combination -heq_z
    have hd34 : (w : ℤ) ∣ X3 ^ 2 - aInt * X4 ^ 2 :=
      (int_prime_dvd_mul hwp ⟨_, hdiv⟩).resolve_left hnbU
    obtain ⟨hwX3, hwX4⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegA hd34
    exact hprim ⟨⟨Y1, hY1⟩, ⟨Y2, hY2⟩, hwX3, hwX4⟩
  · rw [haI, hbI] at heq_z
    have hd1 : (w : ℤ) ∣ X1 ^ 2 - (-(aU * bU)) * (0 : ℤ) ^ 2 := by
      refine ⟨aU * X2 ^ 2 + bU * X3 ^ 2 - (w : ℤ) * aU * bU * X4 ^ 2, ?_⟩
      linear_combination heq_z
    have hwX1 : (w : ℤ) ∣ X1 := (dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegAB hd1).1
    rcases hwX1 with ⟨Y1, hY1⟩
    have hdiv1 : aU * X2 ^ 2 + bU * X3 ^ 2 =
        (w : ℤ) * (Y1 ^ 2 + aU * bU * X4 ^ 2) := by
      apply mul_left_cancel₀ hw_ne_z
      rw [hY1] at heq_z; linear_combination -heq_z
    have hd23 : (w : ℤ) ∣ (aU * X2) ^ 2 - (-(aU * bU)) * X3 ^ 2 := by
      refine ⟨aU * (Y1 ^ 2 + aU * bU * X4 ^ 2), ?_⟩
      linear_combination aU * hdiv1
    obtain ⟨hwaX2, hwX3⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegAB hd23
    have hwX2 : (w : ℤ) ∣ X2 := (int_prime_dvd_mul hwp hwaX2).resolve_left hnaU
    rcases hwX2 with ⟨Y2, hY2⟩; rcases hwX3 with ⟨Y3, hY3⟩
    have hdiv2 : Y1 ^ 2 - (-(aU * bU)) * X4 ^ 2 = (w : ℤ) * (aU * Y2 ^ 2 + bU * Y3 ^ 2) := by
      apply mul_left_cancel₀ hw_ne_z
      rw [hY2, hY3] at hdiv1; linear_combination -hdiv1
    have hwX4 : (w : ℤ) ∣ X4 := (dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegAB ⟨_, hdiv2⟩).2
    exact hprim ⟨⟨Y1, hY1⟩, ⟨Y2, hY2⟩, ⟨Y3, hY3⟩, hwX4⟩

/-- Local non-vanishing of `sunCorePoly4` at any odd prime `w` where `(sunA t, 2 * sunV s t)_ℚ`
ramifies and `x ∈ ℤ_{(w)}`. -/
theorem sunCorePoly4_ne_zero_of_ramified_odd {w : ℕ} {x s t y z : ℚ}
    (hram : IsLocallyRamifiedOdd w (sunA t) (2 * sunV s t))
    (hx : IsLocalInt w x) :
    MvPolynomial.aeval ![x, s, t, y, z] sunCorePoly4 ≠ 0 := by
  intro hcore
  have hwp : w.Prime := hram.1
  have hwne2 : w ≠ 2 := hram.2.1
  have hnw2 : ¬ ((w : ℤ) ∣ 2) := fun hd =>
    hwne2 (((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd)).resolve_left hwp.ne_one)
  let d := sunD t
  let a := sunLittleA t
  let A := sunA t
  let ρ := s / d
  let V := sunV s t
  let B := 2 * V
  let u := y / d
  let ℓ := 2 * x + 1
  have hd_ne : d ≠ 0 := sunD_ne_zero t
  have hA5 : IsDyadicFiveModEight A := sunA_isDyadicFiveModEight t
  have hA_ne : A ≠ 0 := ne_of_gt hA5.1
  have hV_ne : V ≠ 0 := sunV_ne_zero s t
  have hB_ne : B ≠ 0 := mul_ne_zero two_ne_zero hV_ne
  have hB_ne_4 : B ≠ 4 := by
    intro hB4
    have hsq9 : (2 * ρ - 1) ^ 2 = 9 * A := by
      have h1 : (2 * ρ - 1) ^ 2 - 9 * A = 2 * (B - 4) := by
        dsimp [B, V, A]; unfold sunV sunA; ring
      linarith
    have hsqA : ((2 * ρ - 1) / 3) ^ 2 = A := by
      rw [div_pow, hsq9]; norm_num
    exact not_isSquare_rat_of_dyadic_five hA5 ((2 * ρ - 1) / 3) hsqA
  -- Divide `sunCorePoly4 = 0` by `d^4` to obtain `V * (u^2 - A * z^2 + A * ℓ^2 + 2) = 4`:
  have hA0_eq : sunA0 t = A * d ^ 2 := by
    have hsd : sunD t ≠ 0 := sunD_ne_zero t
    dsimp [A, d]; unfold sunA0 sunA sunLittleA
    have h1 : (sunN t / sunD t) ^ 2 * sunD t ^ 2 = sunN t ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsd)]
    linear_combination -4 * h1
  have hU_eq : sunU s t = V * d ^ 2 := by
    have hsd : sunD t ≠ 0 := sunD_ne_zero t
    dsimp [V, d]; unfold sunU sunV sunLittleA
    have h1 : (s / sunD t) ^ 2 * sunD t ^ 2 = s ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsd)]
    have h2 : (s / sunD t) * sunD t ^ 2 = sunD t * s := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hsd, mul_comm]
    have h3 : (sunN t / sunD t) ^ 2 * sunD t ^ 2 = sunN t ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsd)]
    linear_combination -h1 + h2 + 9 * h3
  have hV_eq : V * (u ^ 2 - A * z ^ 2 + A * ℓ ^ 2 + 2) = 4 := by
    rw [sunCorePoly4_aeval_rat] at hcore
    dsimp [u, ℓ]
    have h1 :
        sunU s t * (y ^ 2 - sunA0 t * z ^ 2 + sunA0 t * (2 * x + 1) ^ 2 + 2 * d ^ 2) - 4 * d ^ 4 =
        d ^ 4 * (V * ((y / d) ^ 2 - A * z ^ 2 + A * (2 * x + 1) ^ 2 + 2) - 4) := by
      rw [hA0_eq, hU_eq]; field_simp [hd_ne]
    have h2 := hcore
    change sunU s t * (y ^ 2 - sunA0 t * z ^ 2 + sunA0 t * (2 * x + 1) ^ 2 + 2 * d ^ 2) -
        4 * d ^ 4 = 0 at h2
    rw [h1] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 4 hd_ne)
    linarith
  let Kstar : ℚ := 2 * (B - 4) / (A * B)
  have hKstar_ne : Kstar ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hB_ne_4)) (mul_ne_zero hA_ne hB_ne)
  let r1 : ℚ := (2 * ρ - 1 - 6 * a) / B
  let s1 : ℚ := (3 * A - 2 * a * (2 * ρ - 1)) / (A * B)
  have hK_norm : B * (r1 ^ 2 - A * s1 ^ 2) = Kstar := by
    have halg : ∀ (a0 ρ0 A1 B1 : ℚ), A1 = 1 + 4 * a0 ^ 2 → B1 = 2 * (ρ0 ^ 2 - ρ0 - 9 * a0 ^ 2) →
        A1 ≠ 0 → B1 ≠ 0 →
        B1 * (((2 * ρ0 - 1 - 6 * a0) / B1) ^ 2 - A1 * ((3 * A1 - 2 * a0 * (2 * ρ0 - 1)) / (A1 * B1)) ^ 2) =
          2 * (B1 - 4) / (A1 * B1) := by
      intro a0 ρ0 A1 B1 hA1 hB1 hA1ne hB1ne
      field_simp [hA1ne, hB1ne]
      subst hB1; subst hA1; ring
    exact halg a ρ A B rfl (by dsimp [B, V, ρ, a, d]; unfold sunV; rfl) hA_ne hB_ne
  have hz_eq : z ^ 2 - A * (u / A) ^ 2 = ℓ ^ 2 + Kstar := by
    dsimp [Kstar, B]
    have h1 : A * (u / A) ^ 2 = u ^ 2 / A := by field_simp [hA_ne]
    rw [h1]
    apply mul_left_cancel₀ (mul_ne_zero hA_ne (mul_ne_zero two_ne_zero hV_ne))
    have h2 : A * (2 * V) * (z ^ 2 - u ^ 2 / A) = 2 * V * (A * z ^ 2 - u ^ 2) := by
      have huA : A * (u ^ 2 / A) = u ^ 2 := mul_div_cancel₀ _ hA_ne
      linear_combination -2 * V * huA
    have h3 : A * (2 * V) * (ℓ ^ 2 + 2 * (2 * V - 4) / (A * (2 * V))) =
        A * (2 * V) * ℓ ^ 2 + 2 * (2 * V - 4) := by
      rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero hA_ne (mul_ne_zero two_ne_zero hV_ne))]
    rw [h2, h3]
    linear_combination -2 * hV_eq
  -- Step 1: `IsLocalInt w a` (otherwise `A = 1 + 4 a^2` is a `w`-unit square up to `a.den^2`):
  have ha_int : IsLocalInt w a := by
    by_contra hna
    have hw_den : w ∣ a.den := by
      by_contra hnd; exact hna ((isLocalInt_iff_not_dvd_den hwp a).mpr hnd)
    let ua : ℤ := a.num
    let va : ℤ := (a.den : ℤ)
    have hva_ne : (va : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have ha_rat : a = (ua : ℚ) / (va : ℚ) := (Rat.num_div_den a).symm
    have hnw_ua : ¬ ((w : ℤ) ∣ ua) := by
      intro hdu
      have hg : w ∣ Nat.gcd a.num.natAbs a.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) hw_den
      rw [a.reduced] at hg; exact hwp.not_dvd_one hg
    have hw_va : (w : ℤ) ∣ va := Int.ofNat_dvd.mpr hw_den
    have hA_rep : A = (1 / (va : ℚ)) ^ 2 * ((va ^ 2 + 4 * ua ^ 2 : ℤ) : ℚ) := by
      change 1 + 4 * a ^ 2 = _
      rw [ha_rat]; push_cast; field_simp [hva_ne]
    apply not_isLocallyRamifiedOdd_left_of_unit_square (one_div_ne_zero hva_ne) hA_rep _ hram
    intro _
    refine ⟨?_, ?_⟩
    · intro hd
      have h4u : (w : ℤ) ∣ 4 * ua ^ 2 := by
        have hid : 4 * ua ^ 2 = (va ^ 2 + 4 * ua ^ 2) - va ^ 2 := by ring
        rw [hid]; exact dvd_sub hd (dvd_pow hw_va two_ne_zero)
      rcases int_prime_dvd_mul hwp h4u with h4 | hu2
      · have h22 : (w : ℤ) ∣ (2 : ℤ) * 2 := h4
        rcases int_prime_dvd_mul hwp h22 with h2 | h2 <;> exact hnw2 h2
      · rcases int_prime_dvd_mul hwp (by simpa [sq] using hu2) with h | h <;> exact hnw_ua h
    · refine ⟨(2 * ua : ZMod w), ?_⟩
      have hva0 : (va : ZMod w) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd va w).mpr hw_va
      push_cast; rw [hva0]; ring
  have ha2_int : IsLocalInt w ((sunLittleA t) ^ 2) := by
    rw [sq]; exact isLocalInt_mul hwp ha_int ha_int
  have hA_int : IsLocalInt w A :=
    isLocalInt_add hwp ⟨1, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
      (isLocalInt_mul hwp ⟨4, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero,
        by norm_num⟩ ha2_int)
  -- Step 2: `¬ IsLocalInt w Kstar`:
  have hK_not_int : ¬ IsLocalInt w Kstar := by
    intro hK_int
    rcases ha_int with ⟨ua, va, hnva, hva_z, ha_frac⟩
    have hva_q : (va : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hva_z
    rcases hA_int with ⟨uA, vA, hnvA, hvA_z, hA_frac⟩
    have hvA_q : (vA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_z
    by_cases hρ_int : IsLocalInt w ρ
    · -- `ρ ∈ ℤ_{(w)}` => `B ∈ ℤ_{(w)}`:
      have hB_int : IsLocalInt w B := by
        have hρ2 : IsLocalInt w (ρ ^ 2) := by rw [sq]; exact isLocalInt_mul hwp hρ_int hρ_int
        have h1 : IsLocalInt w (ρ ^ 2 - ρ) := by
          rw [sub_eq_add_neg]; exact isLocalInt_add hwp hρ2 (isLocalInt_neg hρ_int)
        have h2 : IsLocalInt w (-(9 * (sunLittleA t) ^ 2)) :=
          isLocalInt_neg (isLocalInt_mul hwp
            ⟨9, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by norm_num⟩
            ha2_int)
        have hV_int : IsLocalInt w V := by
          change IsLocalInt w (ρ ^ 2 - ρ - 9 * (sunLittleA t) ^ 2)
          rw [sub_eq_add_neg (ρ ^ 2 - ρ)]; exact isLocalInt_add hwp h1 h2
        exact isLocalInt_mul hwp
          ⟨2, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by norm_num⟩
          hV_int
      rcases hB_int with ⟨uB, vB, hnvB, hvB_z, hB_frac⟩
      have hvB_q : (vB : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvB_z
      -- `w` must divide `uA` or `uB`, otherwise both `A` and `B` are `w`-units!
      have hw_uAuB : (w : ℤ) ∣ uA * uB := by
        by_contra hnd
        have hnuA : ¬ ((w : ℤ) ∣ uA) := fun h => hnd (dvd_mul_of_dvd_left h uB)
        have hnuB : ¬ ((w : ℤ) ∣ uB) := fun h => hnd (dvd_mul_of_dvd_right h uA)
        exact not_isLocallyRamifiedOdd_of_both_units_up_to_sq hram
          one_ne_zero one_ne_zero hnuA hnvA hnuB hnvB
          (by change A = _; rw [hA_frac]; ring) (by change B = _; rw [hB_frac]; ring)
      rcases hw_uAuB with ⟨kAB, hkAB⟩
      rcases hK_int with ⟨uK, vK, hnvK, hvK_z, hK_frac⟩
      have hvK_q : (vK : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvK_z
      -- `2 * (B - 4) = A * B * Kstar`:
      have hrel_q : 2 * (B - 4) = A * B * Kstar := by
        dsimp [Kstar]; field_simp [hA_ne, hB_ne]
      rw [hB_frac, hA_frac, hK_frac] at hrel_q
      have hcross_q :
          (2 * (uB - 4 * vB) * vA * vK : ℤ) = ((w : ℤ) * kAB * uK : ℤ) := by
        have hq : ((2 * (uB - 4 * vB) * vA * vK : ℤ) : ℚ) =
            (((w : ℤ) * kAB * uK : ℤ) : ℚ) := by
          have hkAB_q : (uA : ℚ) * (uB : ℚ) = (w : ℚ) * (kAB : ℚ) := by exact_mod_cast hkAB
          push_cast
          have hcl :
              2 * ((uB : ℚ) / (vB : ℚ) - 4) * ((vB : ℚ) * (vA : ℚ) * (vK : ℚ)) =
              ((uA : ℚ) / (vA : ℚ) * ((uB : ℚ) / (vB : ℚ)) * ((uK : ℚ) / (vK : ℚ))) *
                ((vB : ℚ) * (vA : ℚ) * (vK : ℚ)) := by rw [hrel_q]
          field_simp [hvB_q, hvA_q, hvK_q] at hcl
          linear_combination hcl + (uK : ℚ) * hkAB_q
        exact_mod_cast hq
      have hd_lhs : (w : ℤ) ∣ 2 * (uB - 4 * vB) * vA * vK :=
        ⟨kAB * uK, by linear_combination hcross_q⟩
      have hd_uB4 : (w : ℤ) ∣ (uB - 4 * vB) := by
        rcases int_prime_dvd_mul hwp hd_lhs with h1 | hvKd
        · rcases int_prime_dvd_mul hwp h1 with h2 | hvAd
          · exact (int_prime_dvd_mul hwp h2).resolve_left hnw2
          · exact absurd hvAd hnvA
        · exact absurd hvKd hnvK
      -- Hence `B = (1 / vB)^2 * (uB * vB)` with `uB * vB ≡ (2 * vB)^2 ≢ 0 (mod w)`:
      have hB_rep : B = (1 / (vB : ℚ)) ^ 2 * ((uB * vB : ℤ) : ℚ) := by
        rw [hB_frac]; push_cast; field_simp [hvB_q]
      apply not_isLocallyRamifiedOdd_right_of_unit_square (one_div_ne_zero hvB_q) hB_rep _ hram
      intro _
      have huB_mod : (uB : ZMod w) = 4 * (vB : ZMod w) := by
        have h0 : ((uB - 4 * vB : ℤ) : ZMod w) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hd_uB4
        push_cast at h0; exact sub_eq_zero.mp h0
      refine ⟨?_, ?_⟩
      · intro hd
        rcases int_prime_dvd_mul hwp hd with huBd | hvBd
        · have h4v : (w : ℤ) ∣ 4 * vB := by
            have hid : 4 * vB = uB - (uB - 4 * vB) := by ring
            rw [hid]; exact dvd_sub huBd hd_uB4
          rcases int_prime_dvd_mul hwp h4v with h4 | hvBd
          · have h22 : (w : ℤ) ∣ (2 : ℤ) * 2 := h4
            rcases int_prime_dvd_mul hwp h22 with h2 | h2 <;> exact hnw2 h2
          · exact hnvB hvBd
        · exact hnvB hvBd
      · refine ⟨2 * (vB : ZMod w), ?_⟩
        push_cast; rw [huB_mod]; ring
    · -- `¬ IsLocalInt w ρ`: write `ρ = uρ / (w^e * vρ)` (`1 ≤ e`):
      have hρ_ne : ρ ≠ 0 := fun h0 => hρ_int (h0 ▸ isLocalInt_zero hwp.one_lt)
      rcases exists_local_polar_rep hwp hρ_ne with
        ⟨e, uρ, vρ, _, _, hnvρ, hvρ_z, hρ_eq⟩ |
        ⟨uρ, vρ, _, hnvρ, hvρ_z, hρ_eq⟩ |
        ⟨e, uρ, vρ, he1, hnuρ, hnvρ, hvρ_z, hρ_eq⟩
      · exact hρ_int ⟨(w : ℤ) ^ e * uρ, vρ, hnvρ, hvρ_z, by rw [hρ_eq]; push_cast; ring⟩
      · exact hρ_int ⟨uρ, vρ, hnvρ, hvρ_z, hρ_eq⟩
      · have hvρ_q : (vρ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvρ_z
        have hw_q_ne : ((w : ℚ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hwp.ne_zero)
        let bNum : ℤ := 2 * (uρ ^ 2 * va ^ 2 - (w : ℤ) ^ e * uρ * vρ * va ^ 2 -
          9 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * ua ^ 2)
        have hw_dvd_we : (w : ℤ) ∣ (w : ℤ) ^ e := dvd_pow_self (w : ℤ) (by omega)
        have hw_dvd_w2e : (w : ℤ) ∣ (w : ℤ) ^ (2 * e) := dvd_pow_self (w : ℤ) (by omega)
        have hnw_bNum : ¬ ((w : ℤ) ∣ bNum) := by
          intro hd
          have h1 : (w : ℤ) ∣ 2 * uρ ^ 2 * va ^ 2 := by
            have hid : 2 * uρ ^ 2 * va ^ 2 = bNum +
                (w : ℤ) ^ e * (2 * uρ * vρ * va ^ 2) +
                (w : ℤ) ^ (2 * e) * (18 * vρ ^ 2 * ua ^ 2) := by dsimp [bNum]; ring
            rw [hid]
            exact dvd_add (dvd_add hd (dvd_mul_of_dvd_left hw_dvd_we _))
              (dvd_mul_of_dvd_left hw_dvd_w2e _)
          rcases int_prime_dvd_mul hwp h1 with h2u | hva2
          · rcases int_prime_dvd_mul hwp h2u with h2 | hu2
            · exact hnw2 h2
            · rcases int_prime_dvd_mul hwp (by simpa [sq] using hu2) with h | h <;> exact hnuρ h
          · rcases int_prime_dvd_mul hwp (by simpa [sq] using hva2) with h | h <;> exact hnva h
        have hB_rep : B = (1 / ((w : ℚ) ^ e * (vρ : ℚ) * (va : ℚ))) ^ 2 * ((bNum : ℤ) : ℚ) := by
          have hB_def : B = 2 * (ρ ^ 2 - ρ - 9 * a ^ 2) := rfl
          rw [hB_def, hρ_eq, ha_frac]
          dsimp [bNum]; push_cast
          field_simp [hw_q_ne, hvρ_q, hva_q]
          ring
        -- Hence `w ∣ uA`, otherwise both `A` and `B` are `w`-units up to squares!
        have hw_uA : (w : ℤ) ∣ uA := by
          by_contra hnuA
          exact not_isLocallyRamifiedOdd_of_both_units_up_to_sq hram
            one_ne_zero (one_div_ne_zero (mul_ne_zero (mul_ne_zero hw_q_ne hvρ_q) hva_q))
            hnuA hnvA hnw_bNum (fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd))
            (by change A = _; rw [hA_frac]; ring)
            (by change B = _; push_cast; rw [hB_rep, div_one])
        rcases hw_uA with ⟨kA, hkA⟩
        rcases hK_int with ⟨uK, vK, hnvK, hvK_z, hK_frac⟩
        have hvK_q : (vK : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvK_z
        -- Now `A * Kstar = 2 - 8 / B`:
        have hAK_eq : A * Kstar = 2 - 8 / B := by
          dsimp [Kstar]; field_simp [hA_ne, hB_ne]; ring
        have hbNum_q_ne : (bNum : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr (fun h0 => hnw_bNum (h0 ▸ dvd_zero _))
        rw [hA_frac, hK_frac, hB_rep] at hAK_eq
        have hcross_z :
            ((w : ℤ) * kA * uK * bNum : ℤ) =
              ((2 * bNum - 8 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * va ^ 2) * vA * vK : ℤ) := by
          have hq : (((w : ℤ) * kA * uK * bNum : ℤ) : ℚ) =
              (((2 * bNum - 8 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * va ^ 2) * vA * vK : ℤ) : ℚ) := by
            have hkA_q : (uA : ℚ) = (w : ℚ) * (kA : ℚ) := by exact_mod_cast hkA
            push_cast
            have hcl := congrArg (fun q : ℚ => q * ((vA : ℚ) * (vK : ℚ) * (bNum : ℚ))) hAK_eq
            field_simp [hvA_q, hvK_q, hbNum_q_ne, hw_q_ne, hvρ_q, hva_q] at hcl
            linear_combination hcl - (uK : ℚ) * (bNum : ℚ) * hkA_q
          exact_mod_cast hq
        have hd_rhs : (w : ℤ) ∣ (2 * bNum - 8 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * va ^ 2) * vA * vK :=
          ⟨kA * uK * bNum, by linear_combination -hcross_z⟩
        have hd_mid : (w : ℤ) ∣ (2 * bNum - 8 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * va ^ 2) := by
          rcases int_prime_dvd_mul hwp hd_rhs with h1 | hvKd
          · exact (int_prime_dvd_mul hwp h1).resolve_right hnvA
          · exact absurd hvKd hnvK
        have hd_2b : (w : ℤ) ∣ 2 * bNum := by
          have hid : 2 * bNum = (2 * bNum - 8 * (w : ℤ) ^ (2 * e) * vρ ^ 2 * va ^ 2) +
              (w : ℤ) ^ (2 * e) * (8 * vρ ^ 2 * va ^ 2) := by ring
          rw [hid]
          exact dvd_add hd_mid (dvd_mul_of_dvd_left hw_dvd_w2e _)
        exact hnw_bNum ((int_prime_dvd_mul hwp hd_2b).resolve_left hnw2)
  -- Step 3: `ℓ ∈ ℤ_{(w)}` and `Kstar ∉ ℤ_{(w)}` force `μ := 1 + ℓ^2 / Kstar` to be a `w`-unit square mod `w`:
  have hℓ_int : IsLocalInt w ℓ :=
    isLocalInt_add hwp
      (isLocalInt_mul hwp ⟨2, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero,
        by norm_num⟩ hx)
      ⟨1, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
  rcases hℓ_int with ⟨uℓ, vℓ, hnvℓ, hvℓ_z, hℓ_frac⟩
  have hvℓ_q : (vℓ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvℓ_z
  have hw_Kden : w ∣ Kstar.den := by
    by_contra hnd; exact hK_not_int ((isLocalInt_iff_not_dvd_den hwp Kstar).mpr hnd)
  let uK : ℤ := Kstar.num
  let vK : ℤ := (Kstar.den : ℤ)
  have hvK_q : (vK : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Kstar.den_nz
  have hK_rat : Kstar = (uK : ℚ) / (vK : ℚ) := (Rat.num_div_den Kstar).symm
  have hnuK : ¬ ((w : ℤ) ∣ uK) := by
    intro hdu
    have hg : w ∣ Nat.gcd Kstar.num.natAbs Kstar.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) hw_Kden
    rw [Kstar.reduced] at hg; exact hwp.not_dvd_one hg
  have huK_q : (uK : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hnuK (h0 ▸ dvd_zero _))
  have hw_vK : (w : ℤ) ∣ vK := Int.ofNat_dvd.mpr hw_Kden
  let Nμ : ℤ := uK * vℓ ^ 2 + vK * uℓ ^ 2
  let Dμ : ℤ := uK * vℓ ^ 2
  have hnDμ : ¬ ((w : ℤ) ∣ Dμ) := by
    intro hd
    rcases int_prime_dvd_mul hwp hd with hu | hv2
    · exact hnuK hu
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hv2) with h | h <;> exact hnvℓ h
  have hnNμ : ¬ ((w : ℤ) ∣ Nμ) := by
    intro hd
    have hD : (w : ℤ) ∣ Dμ := by
      have hid : Dμ = Nμ - vK * uℓ ^ 2 := by dsimp [Nμ, Dμ]; ring
      rw [hid]; exact dvd_sub hd (dvd_mul_of_dvd_left hw_vK _)
    exact hnDμ hD
  have hDμ_q : (Dμ : ℚ) ≠ 0 := by
    dsimp [Dμ]; push_cast; exact mul_ne_zero huK_q (pow_ne_zero 2 hvℓ_q)
  let cμ : ℤ := Nμ * Dμ
  have hncμ : ¬ ((w : ℤ) ∣ cμ) := fun hd => (int_prime_dvd_mul hwp hd).elim hnNμ hnDμ
  have hcμ_sq : IsSquare (cμ : ZMod w) := by
    refine ⟨(Dμ : ZMod w), ?_⟩
    have hvK0 : (vK : ZMod w) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd vK w).mpr hw_vK
    dsimp [cμ, Nμ, Dμ]; push_cast; rw [hvK0]; ring
  let μ : ℚ := (1 / (Dμ : ℚ)) ^ 2 * (cμ : ℚ)
  have hμ_eq : μ = 1 + ℓ ^ 2 / Kstar := by
    dsimp [μ, cμ, Nμ, Dμ]
    rw [hℓ_frac, hK_rat]
    push_cast
    field_simp [huK_q, hvK_q, hvℓ_q]
  have hram_μ : IsLocallyRamifiedOdd w A (μ * B) :=
    isLocallyRamifiedOdd_mul_right_unit_square hram (one_div_ne_zero hDμ_q) hncμ hcμ_sq
  have hzero_quat : z ^ 2 - A * (u / A) ^ 2 - (μ * B) * (r1 ^ 2 - A * s1 ^ 2) = 0 := by
    have h1 : (μ * B) * (r1 ^ 2 - A * s1 ^ 2) = ℓ ^ 2 + Kstar := by
      rw [mul_assoc, hK_norm, hμ_eq]
      field_simp [hKstar_ne]
      ring
    rw [hz_eq, h1, sub_self]
  obtain ⟨_, _, hr1_0, hs1_0⟩ := quat_zero_norm_anisotropic_of_isLocallyRamifiedOdd hram_μ hzero_quat
  rw [hr1_0, hs1_0] at hK_norm
  simp at hK_norm
  exact hKstar_ne hK_norm.symm

/-- **Core-Factor Soundness of Sun's Polynomial on `ℤ[1/2]`**:
For every `x ∈ ℚ` that is locally integral at all odd primes (`∀ w, w.Prime → w ≠ 2 → IsLocalInt w x`)
and every `(s, t, y, z) ∈ ℚ^4`, `aeval ![x, s, t, y, z] sunCorePoly4 ≠ 0`. -/
theorem sunCorePoly4_sound_of_all_odd_localInt (x : ℚ)
    (hx_odd : ∀ w : ℕ, w.Prime → w ≠ 2 → IsLocalInt w x) (s t y z : ℚ) :
    MvPolynomial.aeval ![x, s, t, y, z] sunCorePoly4 ≠ 0 := by
  obtain ⟨w, hram⟩ :=
    exists_odd_ramified_prime_of_dyadic_five_and_even_val
      (sunA_isDyadicFiveModEight t) (sunV_hasEvenDyadicVal s t)
  exact sunCorePoly4_ne_zero_of_ramified_odd hram (hx_odd w hram.1 hram.2.1)

/-- **Pure-Kernel Integer Soundness of Zhi-Wei Sun's `4`-Unknown Degree-`12` Polynomial
(`hexagon:2612.00791v1`, Theorem 1.2)**:
For every `x ∈ ℤ` (`x ∈ Set.range (Int.cast : ℤ → ℚ)`) and all `s, t, y, z ∈ ℚ`,
`aeval ![x, s, t, y, z] sunPoly4 ≠ 0`. -/
theorem sunPoly4_sound (x : ℚ) (hx : x ∈ Set.range (Int.cast : ℤ → ℚ)) (s t y z : ℚ) :
    MvPolynomial.aeval ![x, s, t, y, z] sunPoly4 ≠ 0 := by
  have hall := (mem_range_intCast_iff_forall_prime_isLocalInt x).mp hx
  rw [sunPoly4_aeval_rat]
  refine mul_ne_zero (sunCorePoly4_sound_of_all_odd_localInt x (fun w hw _ => hall w hw) s t y z) ?_
  rw [sunDyadicPoly4_aeval_rat]
  intro hdyad
  have h3sq : s ^ 2 + t ^ 2 + y ^ 2 = 7 + 8 * x ^ 2 := by linarith
  exact ((dyadic_three_squares_iff x).mpr ⟨s, t, y, h3sq⟩) (hall 2 Nat.prime_two)

/-! ### Cleared-Châtelet Degree-`12` Minimality Theorems -/

/-- **Degree-`1` Denominator Obstruction in Cleared-Norm Châtelet Polynomials**:
If `d(T) = c_1 T + c_0 ∈ ℤ[T]` has degree `1` (`c_1 ≠ 0`), then for *any* polynomial `n(T) ∈ ℤ[T]`,
setting `A_0(T) = d(T)^2 + 4 n(T)^2` and `U(s, T) = s^2 - d(T) s - 9 n(T)^2` produces a rational
witness `(s, t, y, z) ∈ ℚ^4` making `U(s, t) (y^2 - A_0(t) z^2 + A_0(t) (2 x + 1)^2 + 2 d(t)^2) - 4 d(t)^4 = 0`
vanish for **every** `x ∈ ℚ` (including all `x ∈ ℤ`), violating integer soundness. -/
theorem spurious_integer_root_of_degree_1_denominator
    (c1 c0 : ℤ) (hc1 : c1 ≠ 0) (nPoly : Polynomial ℤ) (x : ℚ) :
    ∃ s t y z : ℚ,
      let dVal : ℚ := (c1 : ℚ) * t + (c0 : ℚ)
      let nVal : ℚ := Polynomial.aeval t nPoly
      let A0Val : ℚ := dVal ^ 2 + 4 * nVal ^ 2
      let UVal : ℚ := s ^ 2 - dVal * s - 9 * nVal ^ 2
      UVal * (y ^ 2 - A0Val * z ^ 2 + A0Val * (2 * x + 1) ^ 2 + 2 * dVal ^ 2) -
        4 * dVal ^ 4 = 0 := by
  let t0 : ℚ := -(c0 : ℚ) / (c1 : ℚ)
  have hc1q : (c1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc1
  have hd0 : (c1 : ℚ) * t0 + (c0 : ℚ) = 0 := by
    dsimp [t0]; field_simp [hc1q]; ring
  refine ⟨3 * Polynomial.aeval t0 nPoly, t0, 0, 2 * x + 1, ?_⟩
  dsimp only
  rw [hd0]
  ring

/-- `InDyadicFiveClass q` means `q` lies in the `2`-adic square class of `5` (`∃ r ≠ 0, r^2 * q ∈ 5 + 8 ℤ_{(2)}`
and `0 < q`). -/
def InDyadicFiveClass (q : ℚ) : Prop :=
  ∃ r : ℚ, r ≠ 0 ∧ IsDyadicFiveModEight (r ^ 2 * q)

private lemma inDyadicFiveClass_pos {q : ℚ} (hq : InDyadicFiveClass q) : 0 < q := by
  rcases hq with ⟨r, hr, hpos, _⟩
  exact pos_of_mul_pos_right hpos (le_of_lt (sq_pos_of_ne_zero hr))

private lemma inDyadicFiveClass_mul_sq {q r : ℚ} (hr : r ≠ 0) (hq : InDyadicFiveClass q) :
    InDyadicFiveClass (r ^ 2 * q) := by
  rcases hq with ⟨s, hs, h5⟩
  refine ⟨s / r, div_ne_zero hs hr, ?_⟩
  have heq : (s / r) ^ 2 * (r ^ 2 * q) = s ^ 2 * q := by field_simp [hr]
  rwa [heq]

private lemma inDyadicFiveClass_hasEvenDyadicVal {q : ℚ} (hq : InDyadicFiveClass q) :
    HasEvenDyadicVal q := by
  rcases hq with ⟨r, hr, h5⟩
  obtain ⟨r1, U, hr1, _, _, hUmod, hEq⟩ := exists_squarefree_five_mod_eight_of_dyadic_five h5
  have hU_odd : ¬ ((2 : ℤ) ∣ (U : ℤ)) := by omega
  refine ⟨r1 / r, div_ne_zero hr1 hr, (U : ℤ), 1, hU_odd, by norm_num, ?_⟩
  have hq_eq : q = (r1 / r) ^ 2 * (U : ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    calc r ^ 2 * q = r1 ^ 2 * (U : ℚ) := hEq
      _ = r ^ 2 * ((r1 / r) ^ 2 * (U : ℚ)) := by field_simp [hr]
  push_cast; rw [hq_eq, div_one]

/-- Every positive integer `N` belonging to the product of two `InDyadicFiveClass` rationals
decomposes as `4^b * u` with `0 < u` and `u % 8 = 1`. -/
private lemma pos_int_of_mul_inDyadicFiveClass {N : ℤ} {q1 q2 : ℚ}
    (hq1 : InDyadicFiveClass q1) (hq2 : InDyadicFiveClass q2)
    (hN : (N : ℚ) = q1 * q2) :
    ∃ (b : ℕ) (u : ℤ), 0 < u ∧ u % 8 = 1 ∧ N = (4 : ℤ) ^ b * u := by
  have hN_pos : 0 < N := by
    have hq_pos : 0 < (N : ℚ) := by
      rw [hN]; exact mul_pos (inDyadicFiveClass_pos hq1) (inDyadicFiveClass_pos hq2)
    exact_mod_cast hq_pos
  rcases hq1 with ⟨r1, hr1, h5_1⟩
  rcases hq2 with ⟨r2, hr2, h5_2⟩
  obtain ⟨s1, U1, hs1, hU1_pos, _, hU1_mod, hEq1⟩ :=
    exists_squarefree_five_mod_eight_of_dyadic_five h5_1
  obtain ⟨s2, U2, hs2, hU2_pos, _, hU2_mod, hEq2⟩ :=
    exists_squarefree_five_mod_eight_of_dyadic_five h5_2
  let s : ℚ := (s1 * s2) / (r1 * r2)
  have hs_ne : s ≠ 0 := div_ne_zero (mul_ne_zero hs1 hs2) (mul_ne_zero hr1 hr2)
  have hN_sq : (N : ℚ) = s ^ 2 * ((U1 * U2 : ℕ) : ℚ) := by
    rw [hN]; dsimp [s]
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hr1 hr2))
    calc (r1 * r2) ^ 2 * (q1 * q2)
        = (r1 ^ 2 * q1) * (r2 ^ 2 * q2) := by ring
      _ = (s1 ^ 2 * (U1 : ℚ)) * (s2 ^ 2 * (U2 : ℚ)) := by rw [hEq1, hEq2]
      _ = (r1 * r2) ^ 2 * (((s1 * s2) / (r1 * r2)) ^ 2 * ((U1 * U2 : ℕ) : ℚ)) := by
          push_cast; field_simp [hr1, hr2]
  have hN_toNat_pos : 0 < N.toNat := by omega
  have hex_2pow : ∃ e m : ℕ, 0 < m ∧ ¬ (2 ∣ m) ∧ N.toNat = 2 ^ e * m := by
    by_cases h2 : 2 ∣ N.toNat
    · obtain ⟨e, m, _, hm, hnd, heq⟩ := exists_pow_mul_not_dvd (by decide) hN_toNat_pos h2
      exact ⟨e, m, hm, hnd, heq⟩
    · exact ⟨0, N.toNat, hN_toNat_pos, h2, by simp⟩
  rcases hex_2pow with ⟨e, m, hm_pos, hnot2_m, hN_nat⟩
  have hN_eq : N = (2 : ℤ) ^ e * (m : ℤ) := by
    have h1 : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (le_of_lt hN_pos)
    rw [← h1, hN_nat]; push_cast; rfl
  have hm_odd_z : ¬ ((2 : ℤ) ∣ (m : ℤ)) := fun hd => hnot2_m (Int.ofNat_dvd.mp hd)
  have hU12_odd : ¬ ((2 : ℤ) ∣ ((U1 * U2 : ℕ) : ℤ)) := by
    intro hd
    have hmod : (U1 * U2) % 2 = 1 := by
      rw [Nat.mul_mod, show U1 % 2 = 1 by omega, show U2 % 2 = 1 by omega]
    have hd_nat : 2 ∣ U1 * U2 := Int.ofNat_dvd.mp hd
    omega
  have hN_even_val : HasEvenDyadicVal (N : ℚ) :=
    ⟨s, hs_ne, ((U1 * U2 : ℕ) : ℤ), 1, hU12_odd, by norm_num,
      by rw [hN_sq]; push_cast; ring⟩
  have he_even : Even e := by
    by_contra he_odd
    rw [Nat.not_even_iff_odd] at he_odd
    rcases he_odd with ⟨b, rfl⟩
    have h2b_ne : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
    have hN_odd_val : ¬ HasEvenDyadicVal ((N : ℚ) / ((2 : ℚ) ^ b) ^ 2) := by
      apply not_hasEvenDyadicVal_of_two_mul_odd_unit hm_odd_z (v := 1) (by norm_num)
      rw [hN_eq]; push_cast
      rw [pow_add, pow_mul, pow_one, div_one]
      have hpow : ((2 : ℚ) ^ 2) ^ b = ((2 : ℚ) ^ b) ^ 2 := by
        rw [← pow_mul, mul_comm 2 b, pow_mul]
      rw [hpow]; field_simp [h2b_ne]
    rcases hN_even_val with ⟨rs, hrs, us, vs, hus, hvs, hNs⟩
    exact hN_odd_val ⟨rs / (2 : ℚ) ^ b, div_ne_zero hrs h2b_ne, us, vs, hus, hvs,
      by rw [hNs]; field_simp [h2b_ne]⟩
  rcases he_even with ⟨b, rfl⟩
  have h2_2b : (2 : ℤ) ^ (b + b) = (4 : ℤ) ^ b := by
    calc (2 : ℤ) ^ (b + b) = (2 : ℤ) ^ (2 * b) := by rw [two_mul]
      _ = ((2 : ℤ) ^ 2) ^ b := pow_mul 2 2 b
      _ = (4 : ℤ) ^ b := by norm_num
  let r : ℚ := s / (2 : ℚ) ^ b
  have hr_ne : r ≠ 0 := div_ne_zero hs_ne (pow_ne_zero b two_ne_zero)
  have hm_eq : (m : ℚ) = r ^ 2 * ((U1 * U2 : ℕ) : ℚ) := by
    have h2b_ne : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
    apply mul_left_cancel₀ (pow_ne_zero 2 h2b_ne)
    calc ((2 : ℚ) ^ b) ^ 2 * (m : ℚ)
        = (N : ℚ) := by
            rw [hN_eq]; push_cast
            have : (2 : ℚ) ^ (b + b) = ((2 : ℚ) ^ b) ^ 2 := by rw [pow_add, sq]
            rw [this]
      _ = s ^ 2 * ((U1 * U2 : ℕ) : ℚ) := hN_sq
      _ = ((2 : ℚ) ^ b) ^ 2 * (r ^ 2 * ((U1 * U2 : ℕ) : ℚ)) := by
            dsimp [r]; field_simp [h2b_ne]
  have hr_den_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hcross_q : (m : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 * ((U1 * U2 : ℕ) : ℚ) := by
    have h1 : (m : ℚ) = ((r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2) * ((U1 * U2 : ℕ) : ℚ) := by
      rw [← div_pow, Rat.num_div_den]; exact hm_eq
    rwa [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hr_den_ne)] at h1
  have hcross : (m : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 * ((U1 * U2 : ℕ) : ℤ) := by
    exact_mod_cast hcross_q
  have hr_den_odd : ¬ ((2 : ℤ) ∣ (r.den : ℤ)) := by
    intro hd
    have hnum_d : (2 : ℤ) ∣ r.num := by
      have hrhs : (2 : ℤ) ∣ r.num ^ 2 * ((U1 * U2 : ℕ) : ℤ) := by
        rw [← hcross]; exact dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _
      have hr2 := (int_prime_dvd_mul Nat.prime_two hrhs).resolve_right hU12_odd
      rcases int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hr2) with h | h <;> exact h
    have hg : 2 ∣ Nat.gcd r.num.natAbs r.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hnum_d) (Int.ofNat_dvd.mp hd)
    rw [r.reduced] at hg; omega
  have hr_num_odd : ¬ ((2 : ℤ) ∣ r.num) := by
    intro hd
    have hlhs : (2 : ℤ) ∣ (m : ℤ) * (r.den : ℤ) ^ 2 := by
      rw [hcross]; exact dvd_mul_of_dvd_left (dvd_pow hd two_ne_zero) _
    have hden2 := (int_prime_dvd_mul Nat.prime_two hlhs).resolve_left hm_odd_z
    rcases int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hden2) with h | h <;>
      exact hr_den_odd h
  have hden_sq8 : (r.den : ℤ) ^ 2 % 8 = 1 := odd_sq_mod_eight_int hr_den_odd
  have hnum_sq8 : r.num ^ 2 % 8 = 1 := odd_sq_mod_eight_int hr_num_odd
  have hU12_mod8 : ((U1 * U2 : ℕ) : ℤ) % 8 = 1 := by
    have hnat : (U1 * U2) % 8 = 1 := by rw [Nat.mul_mod, hU1_mod, hU2_mod]
    omega
  have hm_mod8 : (m : ℤ) % 8 = 1 := by
    have hmod_eq := congrArg (fun z : ℤ => z % 8) hcross
    rw [Int.mul_emod, hden_sq8, Int.mul_emod (r.num ^ 2), hnum_sq8, hU12_mod8] at hmod_eq
    omega
  refine ⟨b, (m : ℤ), Int.natCast_pos.mpr hm_pos, hm_mod8, ?_⟩
  rw [hN_eq, h2_2b]

/-- **Degree-`4` Discriminant Minimality Theorem**:
No non-constant polynomial `A_0 ∈ ℤ[T]` of degree `1 ≤ A_0.natDegree ≤ 3` can remain universally in
the `2`-adic square class of `5` (`∀ t : ℚ, InDyadicFiveClass (aeval t A_0)`). -/
theorem no_nonconstant_degree_le_3_universal_dyadic_five
    (A0 : Polynomial ℤ) (hdeg_lo : 1 ≤ A0.natDegree) (hdeg_hi : A0.natDegree ≤ 3) :
    ¬ (∀ t : ℚ, InDyadicFiveClass (Polynomial.aeval t A0)) := by
  intro hall
  have hpos_all : ∀ t : ℚ, 0 < Polynomial.aeval t A0 := fun t => inDyadicFiveClass_pos (hall t)
  have hdeg_cases : A0.natDegree = 1 ∨ A0.natDegree = 2 ∨ A0.natDegree = 3 := by omega
  have hexpand : ∀ t : ℚ,
      Polynomial.aeval t A0 =
        (A0.coeff 0 : ℚ) + (A0.coeff 1 : ℚ) * t + (A0.coeff 2 : ℚ) * t ^ 2 +
          (A0.coeff 3 : ℚ) * t ^ 3 := by
    intro t
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_hi)]
    simp [Finset.sum_range_succ, pow_succ]
  rcases hdeg_cases with hd1 | hd2 | hd3
  · -- Degree `1`: vanishes at `-c_0 / c_1`!
    have hc2 : A0.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc3 : A0.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1 : A0.coeff 1 ≠ 0 := by
      rw [← hd1]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hc1q : (A0.coeff 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc1
    let t0 : ℚ := -(A0.coeff 0 : ℚ) / (A0.coeff 1 : ℚ)
    have h0 : Polynomial.aeval t0 A0 = 0 := by
      rw [hexpand t0, hc2, hc3]; push_cast; dsimp [t0]; field_simp [hc1q]; ring
    linarith [hpos_all t0]
  · -- Degree `2`: `A0(t) = c_0 + c_1 t + c_2 t^2` with `c_2 ≠ 0`:
    have hc3 : A0.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let c0 : ℤ := A0.coeff 0
    let c1 : ℤ := A0.coeff 1
    let c2 : ℤ := A0.coeff 2
    have hc2_ne : c2 ≠ 0 := by
      dsimp [c2]; rw [← hd2]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hexp2 : ∀ t : ℚ, Polynomial.aeval t A0 = (c0 : ℚ) + (c1 : ℚ) * t + (c2 : ℚ) * t ^ 2 := by
      intro t; rw [hexpand t, hc3]; push_cast; dsimp [c0, c1, c2]; ring
    have hc2_pos : 0 < c2 := by
      by_contra hle
      push Not at hle
      have hc2_lt : c2 ≤ -1 := by omega
      let M : ℤ := |c0| + |c1| + 1
      have hval_le : c0 + c1 * M + c2 * M ^ 2 ≤ 0 := by
        have h1 : c0 ≤ |c0| := le_abs_self c0
        have h2 : c1 * M ≤ |c1| * M := mul_le_mul_of_nonneg_right (le_abs_self c1) (by positivity)
        have h3 : c2 * M ^ 2 ≤ (-1) * M ^ 2 := mul_le_mul_of_nonneg_right hc2_lt (sq_nonneg M)
        have h4 : (|c0| + |c1| * M) - M ^ 2 ≤ -1 := by
          have hid : M ^ 2 - |c1| * M - |c0| = (|c0| + 1) * |c0| + |c0| * |c1| + |c1| + 1 := by
            dsimp [M]; ring
          have hnn1 : 0 ≤ (|c0| + 1) * |c0| := mul_nonneg (by positivity) (abs_nonneg c0)
          have hnn2 : 0 ≤ |c0| * |c1| := mul_nonneg (abs_nonneg c0) (abs_nonneg c1)
          have hnn3 : 0 ≤ |c1| := abs_nonneg c1
          linarith
        linarith
      have hposM := hpos_all (M : ℚ)
      rw [hexp2 (M : ℚ)] at hposM
      have hposZ : 0 < c0 + c1 * M + c2 * M ^ 2 := by exact_mod_cast hposM
      omega
    have hc2q : (c2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc2_ne
    -- Step 2a: Evaluate at `t_∞ = 1 / 2^K` to obtain `InDyadicFiveClass (4 * c2 : ℚ)`:
    have hc2_toNat_pos : 0 < c2.toNat := by omega
    have hex_c2 : ∃ e u2 : ℕ, 0 < u2 ∧ ¬ (2 ∣ u2) ∧ c2.toNat = 2 ^ e * u2 := by
      by_cases h2 : 2 ∣ c2.toNat
      · obtain ⟨e, m, _, hm, hnd, heq⟩ := exists_pow_mul_not_dvd (by decide) hc2_toNat_pos h2
        exact ⟨e, m, hm, hnd, heq⟩
      · exact ⟨0, c2.toNat, hc2_toNat_pos, h2, by simp⟩
    rcases hex_c2 with ⟨e, u2, hu2_pos, hnot2_u2, hc2_nat⟩
    have hc2_eq : c2 = (2 : ℤ) ^ e * (u2 : ℤ) := by
      have h1 : (c2.toNat : ℤ) = c2 := Int.toNat_of_nonneg (le_of_lt hc2_pos)
      rw [← h1, hc2_nat]; push_cast; rfl
    let K : ℕ := e + 4
    let tInf : ℚ := 1 / (2 : ℚ) ^ K
    have h2K_ne : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
    let tailZ : ℤ := (u2 : ℤ) + 16 * c1 + (2 : ℤ) ^ (e + 8) * c0
    have htail_odd : ¬ ((2 : ℤ) ∣ tailZ) := by
      intro hd
      have hu2d : (2 : ℤ) ∣ (u2 : ℤ) := by
        have hid : (u2 : ℤ) = tailZ - 2 * (8 * c1 + (2 : ℤ) ^ (e + 7) * c0) := by
          dsimp [tailZ]; rw [show e + 8 = (e + 7) + 1 by omega, pow_succ]; ring
        rw [hid]; exact dvd_sub hd (dvd_mul_right 2 _)
      exact hnot2_u2 (Int.ofNat_dvd.mp hu2d)
    have htInf_eval : ((2 : ℚ) ^ K) ^ 2 * Polynomial.aeval tInf A0 =
        (((2 : ℤ) ^ e * tailZ : ℤ) : ℚ) := by
      rw [hexp2 tInf]
      dsimp [tInf, K, tailZ]
      rw [hc2_eq]; push_cast
      field_simp [h2K_ne]
      have hpow1 : (2 : ℚ) ^ (e + 4) = (2 : ℚ) ^ e * 16 := by rw [pow_add]; norm_num
      have hpow8 : (2 : ℚ) ^ (e + 8) = (2 : ℚ) ^ e * 256 := by rw [pow_add]; norm_num
      rw [hpow1, hpow8]; ring
    have h5_inf : InDyadicFiveClass (((2 : ℤ) ^ e * tailZ : ℤ) : ℚ) := by
      rw [← htInf_eval]
      exact inDyadicFiveClass_mul_sq h2K_ne (hall tInf)
    have he_even : Even e := by
      by_contra he_odd
      rw [Nat.not_even_iff_odd] at he_odd
      rcases he_odd with ⟨a, rfl⟩
      have hev := inDyadicFiveClass_hasEvenDyadicVal h5_inf
      have h2a_ne : (2 : ℚ) ^ a ≠ 0 := pow_ne_zero a two_ne_zero
      have hnot_ev :
          ¬ HasEvenDyadicVal ((((2 : ℤ) ^ (2 * a + 1) * tailZ : ℤ) : ℚ) / ((2 : ℚ) ^ a) ^ 2) := by
        apply not_hasEvenDyadicVal_of_two_mul_odd_unit htail_odd (v := 1) (by norm_num)
        push_cast; rw [pow_add, pow_mul, pow_one, div_one]
        have : ((2 : ℚ) ^ 2) ^ a = ((2 : ℚ) ^ a) ^ 2 := by rw [← pow_mul, mul_comm 2 a, pow_mul]
        rw [this]; field_simp [h2a_ne]
      rcases hev with ⟨rs, hrs, us, vs, hus, hvs, hEqv⟩
      exact hnot_ev ⟨rs / (2 : ℚ) ^ a, div_ne_zero hrs h2a_ne, us, vs, hus, hvs,
        by rw [hEqv]; field_simp [h2a_ne]⟩
    rcases he_even with ⟨a, rfl⟩
    have h5_tail : InDyadicFiveClass (tailZ : ℚ) := by
      have h2a_ne : (2 : ℚ) ^ a ≠ 0 := pow_ne_zero a two_ne_zero
      have heq_t : (tailZ : ℚ) = (1 / (2 : ℚ) ^ a) ^ 2 *
          (((2 : ℤ) ^ (a + a) * tailZ : ℤ) : ℚ) := by
        push_cast
        have : (2 : ℚ) ^ (a + a) = ((2 : ℚ) ^ a) ^ 2 := by
          rw [← two_mul, mul_comm 2 a, pow_mul]
        rw [this]; field_simp [h2a_ne]
      rw [heq_t]
      exact inDyadicFiveClass_mul_sq (one_div_ne_zero h2a_ne) h5_inf
    have h5_const : InDyadicFiveClass 5 := ⟨1, one_ne_zero, by simpa using isDyadicFiveModEight_five⟩
    obtain ⟨bt, ut, _, hut_mod, h5tail_eq⟩ :=
      pos_int_of_mul_inDyadicFiveClass h5_const h5_tail (N := 5 * tailZ) (by push_cast; rfl)
    have hbt0 : bt = 0 := by
      by_contra hbt_ne
      have hd2_rhs : (2 : ℤ) ∣ (4 : ℤ) ^ bt * ut := by
        rcases Nat.exists_eq_succ_of_ne_zero hbt_ne with ⟨bt', rfl⟩
        rw [pow_succ']
        exact ⟨2 * (4 : ℤ) ^ bt' * ut, by ring⟩
      rw [← h5tail_eq] at hd2_rhs
      exact htail_odd ((int_prime_dvd_mul Nat.prime_two hd2_rhs).resolve_left (by norm_num))
    rw [hbt0, pow_zero, one_mul] at h5tail_eq
    have htail_mod8 : tailZ % 8 = 5 := by omega
    have hu2_mod8 : (u2 : ℤ) % 8 = 5 := by
      have hdiff : tailZ - (u2 : ℤ) = 8 * (2 * c1 + (2 : ℤ) ^ (a + a + 5) * c0) := by
        dsimp [tailZ]
        rw [show a + a + 8 = (a + a + 5) + 3 by omega, pow_add]
        norm_num; ring
      omega
    have h4c2_5 : InDyadicFiveClass (4 * (c2 : ℚ)) := by
      refine ⟨1 / (2 : ℚ) ^ (a + 1), one_div_ne_zero (pow_ne_zero (a + 1) two_ne_zero), ?_⟩
      have hprod_eq : (1 / (2 : ℚ) ^ (a + 1)) ^ 2 * (4 * (c2 : ℚ)) = (u2 : ℚ) := by
        rw [hc2_eq]; push_cast
        have hpow : (2 : ℚ) ^ (a + a) * 4 = ((2 : ℚ) ^ (a + 1)) ^ 2 := by
          rw [pow_add (2 : ℚ) a a, pow_add (2 : ℚ) a 1, pow_one]; ring
        have hne : (2 : ℚ) ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) two_ne_zero
        field_simp [hne]; linear_combination (u2 : ℚ) * hpow
      rw [hprod_eq]
      refine ⟨Nat.cast_pos.mpr hu2_pos, ((u2 : ℤ) - 5) / 8, 1, by norm_num, one_ne_zero, ?_⟩
      have hdiv8 : 5 * (1 : ℤ) + 8 * (((u2 : ℤ) - 5) / 8) = (u2 : ℤ) := by omega
      rw [hdiv8]; simp
    -- Step 2b: Vertex `t_0 = -c_1 / (2 c_2)` gives `4 c_2 c_0 - c_1^2 = 4^b * u_Δ` with `u_Δ % 8 = 1`:
    let t0 : ℚ := -(c1 : ℚ) / (2 * (c2 : ℚ))
    let Δ : ℤ := 4 * c2 * c0 - c1 ^ 2
    have hΔ_eq : (Δ : ℚ) = (4 * (c2 : ℚ)) * Polynomial.aeval t0 A0 := by
      rw [hexp2 t0]; dsimp [t0, Δ]; push_cast; field_simp [hc2q]; ring
    obtain ⟨b, uΔ, _, huΔ_mod8, hΔ_fact⟩ :=
      pos_int_of_mul_inDyadicFiveClass h4c2_5 (hall t0) hΔ_eq
    -- Step 2c: Shift `t_1 = (2^b - c_1) / (2 c_2)` yields `4^b * (1 + u_Δ) = 4^{b_1} * u_1` with `u_1 % 8 = 1`:
    let t1 : ℚ := ((2 : ℚ) ^ b - (c1 : ℚ)) / (2 * (c2 : ℚ))
    let N1 : ℤ := (4 : ℤ) ^ b * (1 + uΔ)
    have hN1_eq : (N1 : ℚ) = (4 * (c2 : ℚ)) * Polynomial.aeval t1 A0 := by
      rw [hexp2 t1]
      have ht1_mul : (2 * (c2 : ℚ)) * t1 = (2 : ℚ) ^ b - (c1 : ℚ) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc2q)
      have hquad : (4 * (c2 : ℚ)) * ((c0 : ℚ) + (c1 : ℚ) * t1 + (c2 : ℚ) * t1 ^ 2) =
          4 * (c2 : ℚ) * (c0 : ℚ) + 2 * (c1 : ℚ) * ((2 * (c2 : ℚ)) * t1) +
            ((2 * (c2 : ℚ)) * t1) ^ 2 := by ring
      have hΔq : 4 * (c2 : ℚ) * (c0 : ℚ) - (c1 : ℚ) ^ 2 = (4 : ℚ) ^ b * (uΔ : ℚ) := by
        have h1 : (Δ : ℚ) = (((4 : ℤ) ^ b * uΔ : ℤ) : ℚ) := by rw [hΔ_fact]
        dsimp [Δ] at h1; push_cast at h1; exact h1
      have h4b : ((2 : ℚ) ^ b) ^ 2 = (4 : ℚ) ^ b := by
        rw [← pow_mul, mul_comm b 2, pow_mul]; norm_num
      rw [hquad, ht1_mul]
      dsimp [N1]; push_cast
      linear_combination -hΔq - h4b
    obtain ⟨b1, u1, _, hu1_mod8, hN1_fact⟩ :=
      pos_int_of_mul_inDyadicFiveClass h4c2_5 (hall t1) hN1_eq
    dsimp [N1] at hN1_fact
    have hhalf_odd : ¬ ((2 : ℤ) ∣ ((1 + uΔ) / 2)) := by omega
    have hu1_odd : ¬ ((2 : ℤ) ∣ u1) := by omega
    have h1uΔ : 1 + uΔ = 2 * ((1 + uΔ) / 2) := by omega
    rw [h1uΔ] at hN1_fact
    by_cases hle_b : b ≤ b1
    · rcases Nat.exists_eq_add_of_le hle_b with ⟨d, rfl⟩
      rw [pow_add] at hN1_fact
      have hcancel := mul_left_cancel₀ (pow_ne_zero b (by norm_num : (4 : ℤ) ≠ 0))
        (by linear_combination hN1_fact : (4 : ℤ) ^ b * (2 * ((1 + uΔ) / 2)) =
          (4 : ℤ) ^ b * ((4 : ℤ) ^ d * u1))
      rcases d with _ | d'
      · simp at hcancel
        exact hu1_odd ⟨(1 + uΔ) / 2, hcancel.symm⟩
      · rw [pow_succ'] at hcancel
        have hdiv2 : ((1 + uΔ) / 2) = 2 * ((4 : ℤ) ^ d' * u1) := by linarith
        exact hhalf_odd ⟨(4 : ℤ) ^ d' * u1, hdiv2⟩
    · have hlt_b : b1 + 1 ≤ b := by omega
      rcases Nat.exists_eq_add_of_le hlt_b with ⟨d, rfl⟩
      have hpow_split : (4 : ℤ) ^ (b1 + 1 + d) = (4 : ℤ) ^ b1 * (4 * (4 : ℤ) ^ d) := by
        rw [show b1 + 1 + d = b1 + (1 + d) by omega, pow_add, pow_add, pow_one]
      rw [hpow_split] at hN1_fact
      have hcancel := mul_left_cancel₀ (pow_ne_zero b1 (by norm_num : (4 : ℤ) ≠ 0))
        (by linear_combination hN1_fact :
          (4 : ℤ) ^ b1 * ((4 * (4 : ℤ) ^ d) * (2 * ((1 + uΔ) / 2))) = (4 : ℤ) ^ b1 * u1)
      exact hu1_odd ⟨4 * (4 : ℤ) ^ d * ((1 + uΔ) / 2), by linear_combination -hcancel⟩
  · -- Degree `3`: `A0(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3` with `c_3 ≠ 0` takes negative values on `ℚ`:
    let c0 : ℤ := A0.coeff 0
    let c1 : ℤ := A0.coeff 1
    let c2 : ℤ := A0.coeff 2
    let c3 : ℤ := A0.coeff 3
    have hc3_ne : c3 ≠ 0 := by
      dsimp [c3]; rw [← hd3]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    let M : ℤ := |c0| + |c1| + |c2| + 1
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]; linarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
    have hM_dom : |c0| + |c1| * M + |c2| * M ^ 2 < M ^ 3 := by
      have hid : M ^ 3 - |c2| * M ^ 2 - |c1| * M - |c0| =
          (|c0| + |c1| + 1) * M ^ 2 - |c1| * M - |c0| := by dsimp [M]; ring
      have hM2_ge : M ≤ M ^ 2 := by nlinarith
      have h1 : |c1| * M ≤ |c1| * M ^ 2 := mul_le_mul_of_nonneg_left hM2_ge (abs_nonneg c1)
      have h2 : |c0| ≤ |c0| * M ^ 2 := by
        have hM2_1 : 1 ≤ M ^ 2 := by nlinarith
        nlinarith [abs_nonneg c0]
      nlinarith
    have hM3_pos : 0 < M ^ 3 := pow_pos (by omega : 0 < M) 3
    rcases lt_or_gt_of_ne hc3_ne with hc3_neg | hc3_pos
    · have hc3_le : c3 ≤ -1 := by omega
      have hval_le : c0 + c1 * M + c2 * M ^ 2 + c3 * M ^ 3 < 0 := by
        have h0 : c0 ≤ |c0| := le_abs_self c0
        have h1 : c1 * M ≤ |c1| * M := mul_le_mul_of_nonneg_right (le_abs_self c1) (by omega)
        have h2 : c2 * M ^ 2 ≤ |c2| * M ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self c2) (sq_nonneg M)
        have h3 : c3 * M ^ 3 ≤ (-1) * M ^ 3 :=
          mul_le_mul_of_nonneg_right hc3_le (le_of_lt hM3_pos)
        linarith
      have hposM := hpos_all (M : ℚ)
      rw [hexpand (M : ℚ)] at hposM
      have hposZ : 0 < c0 + c1 * M + c2 * M ^ 2 + c3 * M ^ 3 := by exact_mod_cast hposM
      omega
    · have hc3_ge : 1 ≤ c3 := by omega
      have hval_le : c0 + c1 * (-M) + c2 * (-M) ^ 2 + c3 * (-M) ^ 3 < 0 := by
        have h0 : c0 ≤ |c0| := le_abs_self c0
        have h1 : c1 * (-M) ≤ |c1| * M := by
          have : (-c1) ≤ |c1| := neg_le_abs c1
          nlinarith
        have h2 : c2 * (-M) ^ 2 ≤ |c2| * M ^ 2 := by
          rw [neg_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self c2) (sq_nonneg M)
        have h3 : c3 * (-M) ^ 3 ≤ -M ^ 3 := by
          have hcube : (-M) ^ 3 = -(M ^ 3) := by ring
          rw [hcube]; nlinarith
        linarith
      have hposM := hpos_all ((-M : ℤ) : ℚ)
      rw [hexpand ((-M : ℤ) : ℚ)] at hposM
      have hposZ : 0 < c0 + c1 * (-M) + c2 * (-M) ^ 2 + c3 * (-M) ^ 3 := by exact_mod_cast hposM
      omega

/-! ## Section 2: Faddeev Residue Obstruction Against Linear-Fractional Norm-Coset Shifts -/

/-- Auxiliary polynomial infinite-descent lemma: for any non-square `A ∈ ℚ` and any `α ≠ 0`, `s_0 ∈ ℚ`,
and linear factor `L` non-vanishing at `s_0`, `(X - C s_0) * D^2 = L * (G^2 - C A * H^2)` has no
solution with `D ≠ 0`. -/
private lemma no_simple_zero_norm_eq_poly {A s0 : ℚ} (hAns : ∀ r : ℚ, r ^ 2 ≠ A)
    {L : Polynomial ℚ} (hLs0 : L.eval s0 ≠ 0) :
    ∀ (n : ℕ) (D G H : Polynomial ℚ), D.natDegree ≤ n → D ≠ 0 →
      (Polynomial.X - Polynomial.C s0) * D ^ 2 = L * (G ^ 2 - Polynomial.C A * H ^ 2) → False := by
  intro n
  induction n with
  | zero =>
    intro D G H hdeg hD_ne heq
    -- Evaluate at `s0`: `0 = L(s0) * (G(s0)^2 - A * H(s0)^2)` => `X - C s0` divides `G` and `H` =>
    -- after cancelling `X - C s0`, `D(s0) = 0`, contradicting `natDegree D = 0 ∧ D ≠ 0`!
    have hev0 := congrArg (Polynomial.eval s0) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev0
    have hnorm0 : G.eval s0 ^ 2 - A * H.eval s0 ^ 2 = 0 :=
      (mul_eq_zero.mp hev0.symm).resolve_left hLs0
    have hH0 : H.eval s0 = 0 := by
      by_contra hHne
      exact hAns (G.eval s0 / H.eval s0) (by rw [div_pow]; field_simp [hHne]; linarith)
    have hG0 : G.eval s0 = 0 := by rw [hH0] at hnorm0; simpa using hnorm0
    rcases Polynomial.dvd_iff_isRoot.mpr hG0 with ⟨G1, hG1⟩
    rcases Polynomial.dvd_iff_isRoot.mpr hH0 with ⟨H1, hH1⟩
    have hX_ne : (Polynomial.X - Polynomial.C s0 : Polynomial ℚ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero s0
    have hcancel1 : D ^ 2 = (Polynomial.X - Polynomial.C s0) * L *
        (G1 ^ 2 - Polynomial.C A * H1 ^ 2) := by
      apply mul_left_cancel₀ hX_ne
      calc (Polynomial.X - Polynomial.C s0) * D ^ 2
          = L * (G ^ 2 - Polynomial.C A * H ^ 2) := heq
        _ = (Polynomial.X - Polynomial.C s0) *
              ((Polynomial.X - Polynomial.C s0) * L * (G1 ^ 2 - Polynomial.C A * H1 ^ 2)) := by
            rw [hG1, hH1]; ring
    have hevD := congrArg (Polynomial.eval s0) hcancel1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hevD
    have hD0 : D.eval s0 = 0 := sq_eq_zero_iff.mp hevD
    rcases Polynomial.dvd_iff_isRoot.mpr hD0 with ⟨D1, hD1⟩
    have hD1_ne : D1 ≠ 0 := fun h0 => hD_ne (by rw [hD1, h0, mul_zero])
    have hdeg_eq : D.natDegree = 1 + D1.natDegree := by
      rw [hD1, Polynomial.natDegree_mul hX_ne hD1_ne, Polynomial.natDegree_X_sub_C]
    omega
  | succ n ih =>
    intro D G H hdeg hD_ne heq
    have hev0 := congrArg (Polynomial.eval s0) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev0
    have hnorm0 : G.eval s0 ^ 2 - A * H.eval s0 ^ 2 = 0 :=
      (mul_eq_zero.mp hev0.symm).resolve_left hLs0
    have hH0 : H.eval s0 = 0 := by
      by_contra hHne
      exact hAns (G.eval s0 / H.eval s0) (by rw [div_pow]; field_simp [hHne]; linarith)
    have hG0 : G.eval s0 = 0 := by rw [hH0] at hnorm0; simpa using hnorm0
    rcases Polynomial.dvd_iff_isRoot.mpr hG0 with ⟨G1, hG1⟩
    rcases Polynomial.dvd_iff_isRoot.mpr hH0 with ⟨H1, hH1⟩
    have hX_ne : (Polynomial.X - Polynomial.C s0 : Polynomial ℚ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero s0
    have hcancel1 : D ^ 2 = (Polynomial.X - Polynomial.C s0) * L *
        (G1 ^ 2 - Polynomial.C A * H1 ^ 2) := by
      apply mul_left_cancel₀ hX_ne
      calc (Polynomial.X - Polynomial.C s0) * D ^ 2
          = L * (G ^ 2 - Polynomial.C A * H ^ 2) := heq
        _ = (Polynomial.X - Polynomial.C s0) *
              ((Polynomial.X - Polynomial.C s0) * L * (G1 ^ 2 - Polynomial.C A * H1 ^ 2)) := by
            rw [hG1, hH1]; ring
    have hevD := congrArg (Polynomial.eval s0) hcancel1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hevD
    have hD0 : D.eval s0 = 0 := sq_eq_zero_iff.mp hevD
    rcases Polynomial.dvd_iff_isRoot.mpr hD0 with ⟨D1, hD1⟩
    have hD1_ne : D1 ≠ 0 := fun h0 => hD_ne (by rw [hD1, h0, mul_zero])
    have hdeg_eq : D.natDegree = 1 + D1.natDegree := by
      rw [hD1, Polynomial.natDegree_mul hX_ne hD1_ne, Polynomial.natDegree_X_sub_C]
    have hcancel2 : (Polynomial.X - Polynomial.C s0) * D1 ^ 2 =
        L * (G1 ^ 2 - Polynomial.C A * H1 ^ 2) := by
      apply mul_left_cancel₀ hX_ne
      have hsub := hcancel1
      rw [hD1] at hsub
      calc (Polynomial.X - Polynomial.C s0) * ((Polynomial.X - Polynomial.C s0) * D1 ^ 2)
          = ((Polynomial.X - Polynomial.C s0) * D1) ^ 2 := by ring
        _ = (Polynomial.X - Polynomial.C s0) * L * (G1 ^ 2 - Polynomial.C A * H1 ^ 2) := hsub
        _ = (Polynomial.X - Polynomial.C s0) * (L * (G1 ^ 2 - Polynomial.C A * H1 ^ 2)) := by ring
    exact ih D1 G1 H1 (by omega) hD1_ne hcancel2

/-- **Faddeev Residue Obstruction Against Linear-Fractional Norm-Coset Shifts**:
For every non-square `A ∈ ℚ` (`∀ r : ℚ, r^2 ≠ A`) and every non-degenerate linear-fractional map
`s ↦ (α s + β) / (γ s + δ)` (`α δ - β γ ≠ 0`), there do **not** exist rational functions
`g_N / g_D, h_N / h_D ∈ ℚ(s)` (`g_D ≠ 0`, `h_D ≠ 0`) such that
`(α s + β) / (γ s + δ) = (g_N(s) / g_D(s))^2 - A (h_N(s) / h_D(s))^2` holds outside a finite set of
`s ∈ ℚ`. Consequently, `4`-unknown norm-coset shifts `K_* / B ∈ N_{ℚ(√A)/ℚ}` cannot have degree `1`
in the auxiliary parameter `s` and must have degree `≥ 2` (passing through a Châtelet fiber). -/
theorem no_linear_fractional_quadratic_norm_shift
    {A α β γ δ : ℚ} (hAns : ∀ r : ℚ, r ^ 2 ≠ A) (hdet : α * δ - β * γ ≠ 0)
    (gN gD hN hD : Polynomial ℚ) (hgD : gD ≠ 0) (hhD : hD ≠ 0)
    (S : Finset ℚ)
    (heq_outside : ∀ s : ℚ, s ∉ S → γ * s + δ ≠ 0 → gD.eval s ≠ 0 → hD.eval s ≠ 0 →
      (α * s + β) / (γ * s + δ) = (gN.eval s / gD.eval s) ^ 2 - A * (hN.eval s / hD.eval s) ^ 2) :
    False := by
  let D : Polynomial ℚ := gD * hD
  have hD_ne : D ≠ 0 := mul_ne_zero hgD hhD
  let G : Polynomial ℚ := gN * hD
  let H : Polynomial ℚ := hN * gD
  let Q : Polynomial ℚ :=
    (Polynomial.C α * Polynomial.X + Polynomial.C β) * D ^ 2 -
      (Polynomial.C γ * Polynomial.X + Polynomial.C δ) * (G ^ 2 - Polynomial.C A * H ^ 2)
  -- Show `Q = 0` by picking `s : ℚ` larger than all elements of `S` and all roots of `Q, gD, hD`, and `-δ/γ`:
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    classical
    let bad : Finset ℚ :=
      S ∪ Q.roots.toFinset ∪ gD.roots.toFinset ∪ hD.roots.toFinset ∪
        (if γ = 0 then ∅ else {-δ / γ})
    obtain ⟨s, hs_not_mem⟩ : ∃ s : ℚ, s ∉ bad :=
      Infinite.exists_notMem_finset bad
    have hs_S : s ∉ S := fun h => hs_not_mem (by simp [bad, h])
    have hs_Q : s ∉ Q.roots.toFinset := fun h => hs_not_mem (by simp [bad, h])
    have hs_gD : s ∉ gD.roots.toFinset := fun h => hs_not_mem (by simp [bad, h])
    have hs_hD : s ∉ hD.roots.toFinset := fun h => hs_not_mem (by simp [bad, h])
    have hgD_s : gD.eval s ≠ 0 := fun h0 =>
      hs_gD (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgD).mpr h0))
    have hhD_s : hD.eval s ≠ 0 := fun h0 =>
      hs_hD (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hhD).mpr h0))
    have hγδ_s : γ * s + δ ≠ 0 := by
      intro h0
      by_cases hγ0 : γ = 0
      · rw [hγ0, zero_mul, zero_add] at h0
        apply hdet; rw [hγ0, h0]; ring
      · have hs_eq : s = -δ / γ := by
          apply mul_left_cancel₀ hγ0
          calc γ * s = -δ := by linarith
            _ = γ * (-δ / γ) := by field_simp [hγ0]
        apply hs_not_mem
        simp [bad, hγ0, hs_eq]
    have hrat := heq_outside s hs_S hγδ_s hgD_s hhD_s
    have hQ_s : Q.eval s = 0 := by
      dsimp [Q, D, G, H]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have h1 : (α * s + β) * (gD.eval s * hD.eval s) ^ 2 =
          (γ * s + δ) * (((α * s + β) / (γ * s + δ)) * (gD.eval s * hD.eval s) ^ 2) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hγδ_s]
      have h2 : ((gN.eval s / gD.eval s) ^ 2 - A * (hN.eval s / hD.eval s) ^ 2) *
          (gD.eval s * hD.eval s) ^ 2 =
          (gN.eval s * hD.eval s) ^ 2 - A * (hN.eval s * gD.eval s) ^ 2 := by
        field_simp [hgD_s, hhD_s]
      rw [h1, hrat, h2, sub_self]
    exact hs_Q (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQ_s))
  have hpoly_eq :
      (Polynomial.C α * Polynomial.X + Polynomial.C β) * D ^ 2 =
        (Polynomial.C γ * Polynomial.X + Polynomial.C δ) * (G ^ 2 - Polynomial.C A * H ^ 2) :=
    sub_eq_zero.mp hQ_zero
  by_cases hα : α = 0
  · -- `α = 0` => `β ≠ 0` and `γ ≠ 0`:
    have hβ_ne : β ≠ 0 := fun h0 => hdet (by rw [hα, h0]; ring)
    have hγ_ne : γ ≠ 0 := fun h0 => hdet (by rw [hα, h0]; ring)
    let s0 : ℚ := -δ / γ
    have hlin_γ : Polynomial.C γ * Polynomial.X + Polynomial.C δ =
        Polynomial.C γ * (Polynomial.X - Polynomial.C s0) := by
      dsimp [s0]
      ext k
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases k with _ | _ | k <;> simp
      field_simp [hγ_ne]
    rw [hα, map_zero, zero_mul, zero_add, hlin_γ] at hpoly_eq
    -- Evaluate at `s0`: `β * D(s0)^2 = 0` => `D = (X - C s0) * D1`:
    have hevD := congrArg (Polynomial.eval s0) hpoly_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_mul] at hevD
    have hD0 : D.eval s0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hevD).resolve_left hβ_ne)
    rcases Polynomial.dvd_iff_isRoot.mpr hD0 with ⟨D1, hD1⟩
    have hD1_ne : D1 ≠ 0 := fun h0 => hD_ne (by rw [hD1, h0, mul_zero])
    have hX_ne : (Polynomial.X - Polynomial.C s0 : Polynomial ℚ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero s0
    have hreduced :
        (Polynomial.X - Polynomial.C s0) * D1 ^ 2 =
          Polynomial.C (γ / β) * (G ^ 2 - Polynomial.C A * H ^ 2) := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hβ_ne)
      apply mul_left_cancel₀ hX_ne
      calc (Polynomial.X - Polynomial.C s0) *
              (Polynomial.C β * ((Polynomial.X - Polynomial.C s0) * D1 ^ 2))
          = Polynomial.C β * D ^ 2 := by rw [hD1]; ring
        _ = Polynomial.C γ * (Polynomial.X - Polynomial.C s0) *
              (G ^ 2 - Polynomial.C A * H ^ 2) := hpoly_eq
        _ = (Polynomial.X - Polynomial.C s0) *
              (Polynomial.C β * (Polynomial.C (γ / β) * (G ^ 2 - Polynomial.C A * H ^ 2))) := by
            have hc : Polynomial.C β * Polynomial.C (γ / β) = Polynomial.C γ := by
              rw [← map_mul]; congr 1; field_simp [hβ_ne]
            calc Polynomial.C γ * (Polynomial.X - Polynomial.C s0) *
                    (G ^ 2 - Polynomial.C A * H ^ 2)
                = (Polynomial.X - Polynomial.C s0) *
                    ((Polynomial.C β * Polynomial.C (γ / β)) *
                      (G ^ 2 - Polynomial.C A * H ^ 2)) := by rw [hc]; ring
              _ = _ := by ring
    exact no_simple_zero_norm_eq_poly hAns
      (L := Polynomial.C (γ / β)) (by simp [div_ne_zero hγ_ne hβ_ne])
      D1.natDegree D1 G H le_rfl hD1_ne hreduced
  · -- `α ≠ 0`:
    let s0 : ℚ := -β / α
    have hlin_α : Polynomial.C α * Polynomial.X + Polynomial.C β =
        Polynomial.C α * (Polynomial.X - Polynomial.C s0) := by
      dsimp [s0]
      ext k
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases k with _ | _ | k <;> simp
      field_simp [hα]
    rw [hlin_α] at hpoly_eq
    let L : Polynomial ℚ :=
      Polynomial.C (1 / α) * (Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    have hLs0 : L.eval s0 ≠ 0 := by
      dsimp [L, s0]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      intro h0
      have h1 := (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hα)
      apply hdet
      have h2 : γ * (-β / α) + δ = (α * δ - β * γ) / α := by field_simp [hα]; ring
      rw [h2] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right hα
    have hreduced :
        (Polynomial.X - Polynomial.C s0) * D ^ 2 = L * (G ^ 2 - Polynomial.C A * H ^ 2) := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hα)
      calc Polynomial.C α * ((Polynomial.X - Polynomial.C s0) * D ^ 2)
          = Polynomial.C α * (Polynomial.X - Polynomial.C s0) * D ^ 2 := by ring
        _ = (Polynomial.C γ * Polynomial.X + Polynomial.C δ) *
              (G ^ 2 - Polynomial.C A * H ^ 2) := hpoly_eq
        _ = Polynomial.C α * (L * (G ^ 2 - Polynomial.C A * H ^ 2)) := by
            dsimp [L]
            have hc : Polynomial.C α * Polynomial.C (1 / α) = 1 := by
              rw [← map_mul, mul_one_div_cancel hα, map_one]
            calc (Polynomial.C γ * Polynomial.X + Polynomial.C δ) *
                    (G ^ 2 - Polynomial.C A * H ^ 2)
                = (Polynomial.C α * Polynomial.C (1 / α)) *
                    ((Polynomial.C γ * Polynomial.X + Polynomial.C δ) *
                      (G ^ 2 - Polynomial.C A * H ^ 2)) := by rw [hc, one_mul]
              _ = _ := by ring
    exact no_simple_zero_norm_eq_poly hAns hLs0 D.natDegree D G H le_rfl hD_ne hreduced


/-! ## Section 3: Univariate `3`-Unknown (`m = 3`) Quaternion/Châtelet Reciprocity Obstruction -/

/-! ### Local Square-Class Calculus and Single-Generator Unramified Theorem -/

/-- `InLocalSquareClass p q` holds when `q ∈ ℚ^×` has even `p`-adic valuation and square `p`-unit
residue modulo `p` (`q = r^2 * c` with `r ≠ 0`, `¬ ((p : ℤ) ∣ c)`, and `IsSquare (c : ZMod p)`). -/
def InLocalSquareClass (p : ℕ) (q : ℚ) : Prop :=
  ∃ (r : ℚ) (c : ℤ), r ≠ 0 ∧ ¬ ((p : ℤ) ∣ c) ∧ IsSquare (c : ZMod p) ∧ q = r ^ 2 * (c : ℚ)

private lemma inLocalSquareClass_ne_zero {p : ℕ} {q : ℚ} (hq : InLocalSquareClass p q) : q ≠ 0 := by
  rcases hq with ⟨r, c, hr, hnc, _, rfl⟩
  exact mul_ne_zero (pow_ne_zero 2 hr) (Int.cast_ne_zero.mpr (fun h0 => hnc (h0 ▸ dvd_zero _)))

private lemma inLocalSquareClass_one {p : ℕ} (hp : p.Prime) : InLocalSquareClass p 1 :=
  ⟨1, 1, one_ne_zero, fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), ⟨1, by ring⟩, by simp⟩

private lemma inLocalSquareClass_sq {p : ℕ} (hp : p.Prime) {r : ℚ} (hr : r ≠ 0) :
    InLocalSquareClass p (r ^ 2) :=
  ⟨r, 1, hr, fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), ⟨1, by ring⟩, by simp⟩

private lemma inLocalSquareClass_neg_one {p : ℕ} (hp : p.Prime) (hsq : IsSquare (-1 : ZMod p)) :
    InLocalSquareClass p (-1) := by
  refine ⟨1, -1, one_ne_zero, ?_, by simpa using hsq, by simp⟩
  intro hd
  exact hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hd))

private lemma inLocalSquareClass_mul {p : ℕ} (hp : p.Prime) {q1 q2 : ℚ}
    (h1 : InLocalSquareClass p q1) (h2 : InLocalSquareClass p q2) :
    InLocalSquareClass p (q1 * q2) := by
  rcases h1 with ⟨r1, c1, hr1, hnc1, hsq1, rfl⟩
  rcases h2 with ⟨r2, c2, hr2, hnc2, hsq2, rfl⟩
  refine ⟨r1 * r2, c1 * c2, mul_ne_zero hr1 hr2,
    fun hd => (int_prime_dvd_mul hp hd).elim hnc1 hnc2, ?_, by push_cast; ring⟩
  rw [Int.cast_mul]
  exact hsq1.mul hsq2

private lemma inLocalSquareClass_inv {p : ℕ} {q : ℚ} (hq : InLocalSquareClass p q) :
    InLocalSquareClass p q⁻¹ := by
  rcases hq with ⟨r, c, hr, hnc, hsq, rfl⟩
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hnc (h0 ▸ dvd_zero _))
  refine ⟨1 / (r * (c : ℚ)), c, one_div_ne_zero (mul_ne_zero hr hc_ne), hnc, hsq, ?_⟩
  field_simp [hr, hc_ne]

private lemma inLocalSquareClass_div {p : ℕ} (hp : p.Prime) {q1 q2 : ℚ}
    (h1 : InLocalSquareClass p q1) (h2 : InLocalSquareClass p q2) :
    InLocalSquareClass p (q1 / q2) := by
  rw [div_eq_mul_inv]
  exact inLocalSquareClass_mul hp h1 (inLocalSquareClass_inv h2)

/-- `IsLocallyRamifiedOdd` is symmetric in its two rational quaternion slots. -/
lemma isLocallyRamifiedOdd_symm {w : ℕ} {A B : ℚ}
    (h : IsLocallyRamifiedOdd w A B) : IsLocallyRamifiedOdd w B A := by
  rcases h with ⟨hwp, hw2, rA, rB, aInt, bInt, hrA, hrB, hA, hB, hcases⟩
  refine ⟨hwp, hw2, rB, rA, bInt, aInt, hrB, hrA, hB, hA, ?_⟩
  rcases hcases with ⟨aU, haI, hnaU, hnbI, hlegB⟩ |
      ⟨bU, hnaI, hbI, hnbU, hlegA⟩ |
      ⟨aU, bU, haI, hbI, hnaU, hnbU, hlegAB⟩
  · exact Or.inr (Or.inl ⟨aU, hnbI, haI, hnaU, hlegB⟩)
  · exact Or.inl ⟨bU, hbI, hnbU, hnaI, hlegA⟩
  · refine Or.inr (Or.inr ⟨bU, aU, hbI, haI, hnbU, hnaU, ?_⟩)
    convert hlegAB using 2
    ring

/-- If `B ∈ InLocalSquareClass w`, then `(A, B)_ℚ` never ramifies at the odd prime `w`. -/
lemma not_isLocallyRamifiedOdd_right_of_inLocalSquareClass {w : ℕ} {A B : ℚ}
    (hB : InLocalSquareClass w B) : ¬ IsLocallyRamifiedOdd w A B := by
  intro hram
  have hwp : w.Prime := hram.1
  have : Fact w.Prime := ⟨hwp⟩
  rcases hB with ⟨r, c, hr, hnc, hsq, rfl⟩
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hnc (h0 ▸ dvd_zero _))
  have hram1 : IsLocallyRamifiedOdd w A 1 := by
    have hmul := isLocallyRamifiedOdd_mul_right_unit_square hram
      (one_div_ne_zero (mul_ne_zero hr hc_ne)) hnc hsq
    have hid : ((1 / (r * (c : ℚ))) ^ 2 * (c : ℚ)) * (r ^ 2 * (c : ℚ)) = 1 := by
      field_simp [hr, hc_ne]
    rwa [hid] at hmul
  rcases hram1 with ⟨_, _, _, rB, _, bInt, _, hrB, _, h1eq, hcases⟩
  have hno_oddB : ∀ bU : ℤ, bInt = (w : ℤ) * bU → ¬ ((w : ℤ) ∣ bU) → False := by
    intro bU hbI hnbU
    have hden_ne : (rB.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rB.den_nz
    have hq : (rB.den : ℚ) ^ 2 = (rB.num : ℚ) ^ 2 * ((w : ℚ) * (bU : ℚ)) := by
      have h1 : (1 : ℚ) = ((rB.num : ℚ) ^ 2 / (rB.den : ℚ) ^ 2) * ((w : ℚ) * (bU : ℚ)) := by
        rw [← div_pow, Rat.num_div_den]
        have hb_cast : ((w : ℚ) * (bU : ℚ)) = (bInt : ℚ) := by rw [hbI]; push_cast; rfl
        rwa [hb_cast]
      have h2 := congrArg (fun z : ℚ => z * (rB.den : ℚ) ^ 2) h1
      field_simp [hden_ne] at h2
      linarith
    have hz : (rB.den : ℤ) ^ 2 = rB.num ^ 2 * ((w : ℤ) * bU) := by exact_mod_cast hq
    have hd_den : (w : ℤ) ∣ (rB.den : ℤ) := by
      have hd2 : (w : ℤ) ∣ (rB.den : ℤ) ^ 2 := ⟨rB.num ^ 2 * bU, by linear_combination hz⟩
      rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    have hnd_num : ¬ ((w : ℤ) ∣ rB.num) := by
      intro hdu
      have hg : w ∣ Nat.gcd rB.num.natAbs rB.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) (Int.ofNat_dvd.mp hd_den)
      rw [rB.reduced] at hg
      exact hwp.not_dvd_one hg
    rcases hd_den with ⟨kD, hkD⟩
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : (w : ℤ) * kD ^ 2 = rB.num ^ 2 * bU := by
      apply mul_left_cancel₀ hw_ne
      rw [hkD] at hz
      linear_combination hz
    rcases int_prime_dvd_mul hwp ⟨kD ^ 2, hcancel.symm⟩ with hr2 | hbUd
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hr2) with h | h <;> exact hnd_num h
    · exact hnbU hbUd
  rcases hcases with ⟨_, _, _, hnbI, hlegB⟩ | ⟨bU, _, hbI, hnbU, _⟩ | ⟨_, bU, _, hbI, _, hnbU, _⟩
  · have hden_ne : (rB.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rB.den_nz
    have hq : (rB.den : ℚ) ^ 2 = (rB.num : ℚ) ^ 2 * (bInt : ℚ) := by
      have h1 : (1 : ℚ) = ((rB.num : ℚ) ^ 2 / (rB.den : ℚ) ^ 2) * (bInt : ℚ) := by
        rw [← div_pow, Rat.num_div_den]; exact h1eq
      have h2 := congrArg (fun z : ℚ => z * (rB.den : ℚ) ^ 2) h1
      field_simp [hden_ne] at h2
      linarith
    have hz : (rB.den : ℤ) ^ 2 = rB.num ^ 2 * bInt := by exact_mod_cast hq
    have hnd_num : ¬ ((w : ℤ) ∣ rB.num) := by
      intro hdu
      have hd2 : (w : ℤ) ∣ (rB.den : ℤ) ^ 2 := by
        rw [hz]; exact dvd_mul_of_dvd_left (dvd_pow hdu two_ne_zero) _
      have hd_den : (w : ℤ) ∣ (rB.den : ℤ) := by
        rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
      have hg : w ∣ Nat.gcd rB.num.natAbs rB.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) (Int.ofNat_dvd.mp hd_den)
      rw [rB.reduced] at hg
      exact hwp.not_dvd_one hg
    have hnum_zmod : (rB.num : ZMod w) ≠ 0 := fun h0 =>
      hnd_num ((ZMod.intCast_zmod_eq_zero_iff_dvd rB.num w).mp h0)
    have hsq_bInt : IsSquare (bInt : ZMod w) := by
      refine ⟨(rB.den : ZMod w) * (rB.num : ZMod w)⁻¹, ?_⟩
      have hz_mod := congrArg (Int.cast : ℤ → ZMod w) hz
      push_cast at hz_mod
      have h1 : (bInt : ZMod w) = (rB.den : ZMod w) ^ 2 * ((rB.num : ZMod w) ^ 2)⁻¹ := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hnum_zmod)
        calc (rB.num : ZMod w) ^ 2 * (bInt : ZMod w)
            = (rB.den : ZMod w) ^ 2 := hz_mod.symm
          _ = (rB.num : ZMod w) ^ 2 * ((rB.den : ZMod w) ^ 2 * ((rB.num : ZMod w) ^ 2)⁻¹) := by
              field_simp [hnum_zmod]
      rw [h1]; field_simp [hnum_zmod]
    exact ((legendreSym.eq_neg_one_iff w).mp hlegB) hsq_bInt
  · exact hno_oddB bU hbI hnbU
  · exact hno_oddB bU hbI hnbU

lemma not_isLocallyRamifiedOdd_left_of_inLocalSquareClass {w : ℕ} {A B : ℚ}
    (hA : InLocalSquareClass w A) : ¬ IsLocallyRamifiedOdd w A B :=
  fun h => not_isLocallyRamifiedOdd_right_of_inLocalSquareClass hA (isLocallyRamifiedOdd_symm h)

/-- When `-1` is a square modulo `w`, `(Q, Q)_ℚ` is unramified at `w` for every `Q ∈ ℚ`. -/
lemma not_isLocallyRamifiedOdd_self_of_isSquare_neg_one {w : ℕ} {Q : ℚ}
    (hsq_neg1 : IsSquare (-1 : ZMod w)) : ¬ IsLocallyRamifiedOdd w Q Q := by
  intro hram
  have hwp : w.Prime := hram.1
  have : Fact w.Prime := ⟨hwp⟩
  rcases hram with ⟨_, _, rA, rB, aInt, bInt, hrA, hrB, hA, hB, hcases⟩
  have heq : rA ^ 2 * (aInt : ℚ) = rB ^ 2 * (bInt : ℚ) := hA.symm.trans hB
  let s : ℚ := rA / rB
  have hs_den : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hrel_q : (s.num : ℚ) ^ 2 * (aInt : ℚ) = (s.den : ℚ) ^ 2 * (bInt : ℚ) := by
    have h1 : s ^ 2 * (aInt : ℚ) = (bInt : ℚ) := by
      dsimp [s]; field_simp [hrB]; linear_combination heq
    have h2 : ((s.num : ℚ) ^ 2 * (aInt : ℚ)) / (s.den : ℚ) ^ 2 = (bInt : ℚ) := by
      rw [← div_mul_eq_mul_div, ← div_pow, Rat.num_div_den]; exact h1
    linear_combination (div_eq_iff (pow_ne_zero 2 hs_den)).mp h2
  have hrel_z : s.num ^ 2 * aInt = (s.den : ℤ) ^ 2 * bInt := by exact_mod_cast hrel_q
  have hparity_contra : ∀ (xU yInt : ℤ) (q : ℚ),
      q.num ^ 2 * ((w : ℤ) * xU) = (q.den : ℤ) ^ 2 * yInt →
      ¬ ((w : ℤ) ∣ xU) → ¬ ((w : ℤ) ∣ yInt) → False := by
    intro xU yInt q hcz hnxU hny
    have hd_den : (w : ℤ) ∣ (q.den : ℤ) := by
      have hd_rhs : (w : ℤ) ∣ (q.den : ℤ) ^ 2 * yInt :=
        ⟨q.num ^ 2 * xU, by linear_combination -hcz⟩
      have hd2 := (int_prime_dvd_mul hwp hd_rhs).resolve_right hny
      rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
    have hnd_num : ¬ ((w : ℤ) ∣ q.num) := by
      intro hdu
      have hg : w ∣ Nat.gcd q.num.natAbs q.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) (Int.ofNat_dvd.mp hd_den)
      rw [q.reduced] at hg
      exact hwp.not_dvd_one hg
    rcases hd_den with ⟨kD, hkD⟩
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : q.num ^ 2 * xU = (w : ℤ) * (kD ^ 2 * yInt) := by
      apply mul_left_cancel₀ hw_ne
      rw [hkD] at hcz
      linear_combination hcz
    rcases int_prime_dvd_mul hwp ⟨_, hcancel⟩ with hq2 | hxUd
    · rcases int_prime_dvd_mul hwp (by simpa [sq] using hq2) with h | h <;> exact hnd_num h
    · exact hnxU hxUd
  rcases hcases with ⟨aU, haI, hnaU, hnbI, _⟩ |
      ⟨bU, hnaI, hbI, hnbU, _⟩ |
      ⟨aU, bU, haI, hbI, hnaU, hnbU, hlegAB⟩
  · rw [haI] at hrel_z
    exact hparity_contra aU bInt s hrel_z hnaU hnbI
  · rw [hbI] at hrel_z
    let sInv : ℚ := rB / rA
    have hsInv_den : (sInv.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr sInv.den_nz
    have hrel2_q : (sInv.num : ℚ) ^ 2 * ((w : ℚ) * (bU : ℚ)) =
        (sInv.den : ℚ) ^ 2 * (aInt : ℚ) := by
      have h1 : sInv ^ 2 * ((w : ℚ) * (bU : ℚ)) = (aInt : ℚ) := by
        have hb_cast : ((w : ℚ) * (bU : ℚ)) = (bInt : ℚ) := by rw [hbI]; push_cast; rfl
        rw [hb_cast]; dsimp [sInv]; field_simp [hrA]; linear_combination -heq
      have h2 : ((sInv.num : ℚ) ^ 2 * ((w : ℚ) * (bU : ℚ))) / (sInv.den : ℚ) ^ 2 =
          (aInt : ℚ) := by
        rw [← div_mul_eq_mul_div, ← div_pow, Rat.num_div_den]; exact h1
      linear_combination (div_eq_iff (pow_ne_zero 2 hsInv_den)).mp h2
    have hrel2_z : sInv.num ^ 2 * ((w : ℤ) * bU) = (sInv.den : ℤ) ^ 2 * aInt := by
      exact_mod_cast hrel2_q
    exact hparity_contra bU aInt sInv hrel2_z hnbU hnaI
  · rw [haI, hbI] at hrel_z
    have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hcancel : s.num ^ 2 * aU = (s.den : ℤ) ^ 2 * bU := by
      apply mul_left_cancel₀ hw_ne
      linear_combination hrel_z
    have hnd_num : ¬ ((w : ℤ) ∣ s.num) := by
      intro hdu
      have hd_rhs : (w : ℤ) ∣ (s.den : ℤ) ^ 2 * bU := by
        rw [← hcancel]; exact dvd_mul_of_dvd_left (dvd_pow hdu two_ne_zero) _
      have hd2 := (int_prime_dvd_mul hwp hd_rhs).resolve_right hnbU
      have hd_den : (w : ℤ) ∣ (s.den : ℤ) := by
        rcases int_prime_dvd_mul hwp (by simpa [sq] using hd2) with h | h <;> exact h
      have hg : w ∣ Nat.gcd s.num.natAbs s.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) (Int.ofNat_dvd.mp hd_den)
      rw [s.reduced] at hg
      exact hwp.not_dvd_one hg
    have hnum_zmod : (s.num : ZMod w) ≠ 0 := fun h0 =>
      hnd_num ((ZMod.intCast_zmod_eq_zero_iff_dvd s.num w).mp h0)
    have hsq_prod : IsSquare ((-aU * bU : ℤ) : ZMod w) := by
      rcases hsq_neg1 with ⟨i0, hi0⟩
      refine ⟨i0 * (s.den : ZMod w) * (bU : ZMod w) * (s.num : ZMod w)⁻¹, ?_⟩
      have hc_mod := congrArg (Int.cast : ℤ → ZMod w) hcancel
      push_cast at hc_mod ⊢
      have haU_eq : (aU : ZMod w) =
          (s.den : ZMod w) ^ 2 * (bU : ZMod w) * ((s.num : ZMod w) ^ 2)⁻¹ := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hnum_zmod)
        calc (s.num : ZMod w) ^ 2 * (aU : ZMod w)
            = (s.den : ZMod w) ^ 2 * (bU : ZMod w) := hc_mod
          _ = (s.num : ZMod w) ^ 2 *
                ((s.den : ZMod w) ^ 2 * (bU : ZMod w) * ((s.num : ZMod w) ^ 2)⁻¹) := by
              field_simp [hnum_zmod]
      have hi0_sq : (-1 : ZMod w) = i0 * i0 := hi0
      rw [haU_eq]
      calc -((s.den : ZMod w) ^ 2 * (bU : ZMod w) * ((s.num : ZMod w) ^ 2)⁻¹) * (bU : ZMod w)
          = (-1 : ZMod w) * ((s.den : ZMod w) ^ 2 * (bU : ZMod w) ^ 2 * ((s.num : ZMod w) ^ 2)⁻¹) := by
            ring
        _ = (i0 * i0) * ((s.den : ZMod w) ^ 2 * (bU : ZMod w) ^ 2 * ((s.num : ZMod w) ^ 2)⁻¹) := by
            rw [hi0_sq]
        _ = (i0 * (s.den : ZMod w) * (bU : ZMod w) * (s.num : ZMod w)⁻¹) *
              (i0 * (s.den : ZMod w) * (bU : ZMod w) * (s.num : ZMod w)⁻¹) := by
            field_simp [hnum_zmod]
    rw [neg_mul] at hsq_prod
    exact ((legendreSym.eq_neg_one_iff w).mp hlegAB) hsq_prod

/-- Subgroup of `ℚ^×` generated by `InLocalSquareClass p` and a single nonzero element `Q ∈ ℚ^×`. -/
def InSingleGenGroup (p : ℕ) (Q x : ℚ) : Prop :=
  InLocalSquareClass p x ∨ ∃ μ : ℚ, InLocalSquareClass p μ ∧ x = μ * Q

private lemma inSingleGenGroup_of_sqClass {p : ℕ} {Q x : ℚ} (hx : InLocalSquareClass p x) :
    InSingleGenGroup p Q x := Or.inl hx

private lemma inSingleGenGroup_self {p : ℕ} (hp : p.Prime) (Q : ℚ) :
    InSingleGenGroup p Q Q :=
  Or.inr ⟨1, inLocalSquareClass_one hp, (one_mul Q).symm⟩

private lemma inSingleGenGroup_mul {p : ℕ} (hp : p.Prime) {Q : ℚ} (hQ : Q ≠ 0) {x y : ℚ}
    (hx : InSingleGenGroup p Q x) (hy : InSingleGenGroup p Q y) :
    InSingleGenGroup p Q (x * y) := by
  rcases hx with hx0 | ⟨μx, hμx, rfl⟩ <;> rcases hy with hy0 | ⟨μy, hμy, rfl⟩
  · exact Or.inl (inLocalSquareClass_mul hp hx0 hy0)
  · refine Or.inr ⟨x * μy, inLocalSquareClass_mul hp hx0 hμy, by ring⟩
  · refine Or.inr ⟨μx * y, inLocalSquareClass_mul hp hμx hy0, by ring⟩
  · refine Or.inl ?_
    have hid : (μx * Q) * (μy * Q) = (μx * μy) * Q ^ 2 := by ring
    rw [hid]
    exact inLocalSquareClass_mul hp (inLocalSquareClass_mul hp hμx hμy) (inLocalSquareClass_sq hp hQ)

private lemma inSingleGenGroup_inv {p : ℕ} (hp : p.Prime) {Q : ℚ} (hQ : Q ≠ 0) {x : ℚ}
    (hx : InSingleGenGroup p Q x) :
    InSingleGenGroup p Q x⁻¹ := by
  rcases hx with hx0 | ⟨μ, hμ, rfl⟩
  · exact Or.inl (inLocalSquareClass_inv hx0)
  · refine Or.inr ⟨μ⁻¹ * (1 / Q) ^ 2,
      inLocalSquareClass_mul hp (inLocalSquareClass_inv hμ)
        (inLocalSquareClass_sq hp (one_div_ne_zero hQ)), ?_⟩
    have hμ_ne : μ ≠ 0 := inLocalSquareClass_ne_zero hμ
    field_simp [hμ_ne, hQ]

private lemma inSingleGenGroup_div {p : ℕ} (hp : p.Prime) {Q : ℚ} (hQ : Q ≠ 0) {x y : ℚ}
    (hx : InSingleGenGroup p Q x) (hy : InSingleGenGroup p Q y) :
    InSingleGenGroup p Q (x / y) := by
  rw [div_eq_mul_inv]
  exact inSingleGenGroup_mul hp hQ hx (inSingleGenGroup_inv hp hQ hy)

private lemma inSingleGenGroup_multiset_prod {p : ℕ} (hp : p.Prime) {Q : ℚ} (hQ : Q ≠ 0)
    (M : Multiset ℚ) (hM : ∀ x ∈ M, InSingleGenGroup p Q x) :
    InSingleGenGroup p Q M.prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using inSingleGenGroup_of_sqClass (inLocalSquareClass_one hp)
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact inSingleGenGroup_mul hp hQ (hM a (Multiset.mem_cons_self a s))
      (ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx)))

/-- **Single-Generator Unramified Theorem**:
At any odd prime `p` with `-1` a square mod `p` (`p % 4 = 1`), any two elements `A, B ∈ ℚ^×`
belonging to the same single-generator coset subgroup `InSingleGenGroup p Q` (`Q ≠ 0`) have
trivial Hilbert symbol (`¬ IsLocallyRamifiedOdd p A B`). -/
theorem not_isLocallyRamifiedOdd_of_single_generator {p : ℕ} {Q A B : ℚ}
    (hsq_neg1 : IsSquare (-1 : ZMod p))
    (hA : InSingleGenGroup p Q A) (hB : InSingleGenGroup p Q B) :
    ¬ IsLocallyRamifiedOdd p A B := by
  rcases hA with hA0 | ⟨μA, hμA, rfl⟩
  · exact not_isLocallyRamifiedOdd_left_of_inLocalSquareClass hA0
  · rcases hB with hB0 | ⟨μB, hμB, rfl⟩
    · exact not_isLocallyRamifiedOdd_right_of_inLocalSquareClass hB0
    · intro hram
      rcases inLocalSquareClass_inv hμB with ⟨rB, cB, hrB, hncB, hsqB, hinvB⟩
      have hμB_ne : μB ≠ 0 := inLocalSquareClass_ne_zero hμB
      have hram1 : IsLocallyRamifiedOdd p (μA * Q) Q := by
        have hm := isLocallyRamifiedOdd_mul_right_unit_square hram hrB hncB hsqB
        have hid : (rB ^ 2 * (cB : ℚ)) * (μB * Q) = Q := by
          rw [← hinvB]; field_simp [hμB_ne]
        rwa [hid] at hm
      have hram_sym := isLocallyRamifiedOdd_symm hram1
      rcases inLocalSquareClass_inv hμA with ⟨rA, cA, hrA, hncA, hsqA, hinvA⟩
      have hμA_ne : μA ≠ 0 := inLocalSquareClass_ne_zero hμA
      have hram2 : IsLocallyRamifiedOdd p Q Q := by
        have hm := isLocallyRamifiedOdd_mul_right_unit_square hram_sym hrA hncA hsqA
        have hid : (rA ^ 2 * (cA : ℚ)) * (μA * Q) = Q := by
          rw [← hinvA]; field_simp [hμA_ne]
        rwa [hid] at hm
      exact not_isLocallyRamifiedOdd_self_of_isSquare_neg_one hsq_neg1 hram2

/-! ### Local Integrality Subring `ℤ_{(p)}` and Reduction Homomorphism `ℤ_{(p)} →+* ZMod p` -/

/-- The localization subring `ℤ_{(p)} = {q ∈ ℚ | IsLocalInt p q}` for a prime `p`. -/
def localIntSubring (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q : ℚ | IsLocalInt p q}
  mul_mem' {a b} ha hb := isLocalInt_mul hp ha hb
  one_mem' := ⟨1, 1, fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
  add_mem' {a b} ha hb := isLocalInt_add hp ha hb
  zero_mem' := ⟨0, 1, fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
  neg_mem' {a} ha := by
    rcases ha with ⟨u, v, hnv, hvz, hEq⟩
    exact ⟨-u, v, hnv, hvz, by rw [hEq]; push_cast; ring⟩

/-- Modular reduction `ℤ_{(p)} → ZMod p` sending `q` to `q.num * (q.den)⁻¹`. -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

private lemma ratModP_div {p : ℕ} (hp : p.Prime) (u v : ℤ) (hnv : ¬ ((p : ℤ) ∣ v)) :
    ratModP p ((u : ℚ) / (v : ℚ)) = (u : ZMod p) * ((v : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let q : ℚ := (u : ℚ) / (v : ℚ)
  have hv_nz : v ≠ 0 := fun h0 => hnv (h0 ▸ dvd_zero _)
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_nz
  have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (q.num : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (u : ℚ) / (v : ℚ) := Rat.num_div_den q
    have h2 := congrArg (fun z : ℚ => z * ((q.den : ℚ) * (v : ℚ))) h1
    field_simp [hden_q, hv_q] at h2
    linarith
  have hcross_z : q.num * v = u * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hq_int : IsLocalInt p q := ⟨u, v, hnv, hv_nz, rfl⟩
  have hnd_den : ¬ (p ∣ q.den) := (isLocalInt_iff_not_dvd_den hp q).mp hq_int
  have hv_zmod : (v : ZMod p) ≠ 0 := fun h0 =>
    hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h0)
  have hden_zmod : (q.den : ZMod p) ≠ 0 := fun h0 =>
    hnd_den ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hmod := congrArg (Int.cast : ℤ → ZMod p) hcross_z
  push_cast at hmod
  change (q.num : ZMod p) * ((q.den : ZMod p))⁻¹ = (u : ZMod p) * ((v : ZMod p))⁻¹
  apply mul_right_cancel₀ (mul_ne_zero hden_zmod hv_zmod)
  calc (q.num : ZMod p) * ((q.den : ZMod p))⁻¹ * ((q.den : ZMod p) * (v : ZMod p))
      = (q.num : ZMod p) * (v : ZMod p) := by field_simp [hden_zmod]
    _ = (u : ZMod p) * (q.den : ZMod p) := hmod
    _ = (u : ZMod p) * ((v : ZMod p))⁻¹ * ((q.den : ZMod p) * (v : ZMod p)) := by
        field_simp [hv_zmod]

/-- The canonical reduction ring homomorphism `ℤ_{(p)} →+* ZMod p`. -/
def ratModPHom (p : ℕ) (hp : p.Prime) : localIntSubring p hp →+* ZMod p where
  toFun x := ratModP p x.1
  map_one' := by
    have h := ratModP_div hp 1 1 (fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd))
    simpa using h
  map_mul' x y := by
    have : Fact p.Prime := ⟨hp⟩
    rcases x.2 with ⟨ux, vx, hnvx, _, hxEq⟩
    rcases y.2 with ⟨uy, vy, hnvy, _, hyEq⟩
    have hnvxy : ¬ ((p : ℤ) ∣ vx * vy) := fun hd => (int_prime_dvd_mul hp hd).elim hnvx hnvy
    have hxy : (x.1 * y.1 : ℚ) = ((ux * uy : ℤ) : ℚ) / ((vx * vy : ℤ) : ℚ) := by
      rw [hxEq, hyEq]; push_cast; ring
    have hvx_z : (vx : ZMod p) ≠ 0 := fun h0 =>
      hnvx ((ZMod.intCast_zmod_eq_zero_iff_dvd vx p).mp h0)
    have hvy_z : (vy : ZMod p) ≠ 0 := fun h0 =>
      hnvy ((ZMod.intCast_zmod_eq_zero_iff_dvd vy p).mp h0)
    change ratModP p (x.1 * y.1) = ratModP p x.1 * ratModP p y.1
    rw [hxy, hxEq, hyEq, ratModP_div hp (ux * uy) (vx * vy) hnvxy,
      ratModP_div hp ux vx hnvx, ratModP_div hp uy vy hnvy]
    push_cast
    field_simp [hvx_z, hvy_z]
  map_zero' := by
    have h := ratModP_div hp 0 1 (fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd))
    simpa using h
  map_add' x y := by
    have : Fact p.Prime := ⟨hp⟩
    rcases x.2 with ⟨ux, vx, hnvx, hvxz, hxEq⟩
    rcases y.2 with ⟨uy, vy, hnvy, hvyz, hyEq⟩
    have hnvxy : ¬ ((p : ℤ) ∣ vx * vy) := fun hd => (int_prime_dvd_mul hp hd).elim hnvx hnvy
    have hvxq : (vx : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvxz
    have hvyq : (vy : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvyz
    have hxy : (x.1 + y.1 : ℚ) = ((ux * vy + uy * vx : ℤ) : ℚ) / ((vx * vy : ℤ) : ℚ) := by
      rw [hxEq, hyEq]; push_cast; field_simp [hvxq, hvyq]
    have hvx_z : (vx : ZMod p) ≠ 0 := fun h0 =>
      hnvx ((ZMod.intCast_zmod_eq_zero_iff_dvd vx p).mp h0)
    have hvy_z : (vy : ZMod p) ≠ 0 := fun h0 =>
      hnvy ((ZMod.intCast_zmod_eq_zero_iff_dvd vy p).mp h0)
    change ratModP p (x.1 + y.1) = ratModP p x.1 + ratModP p y.1
    rw [hxy, hxEq, hyEq, ratModP_div hp (ux * vy + uy * vx) (vx * vy) hnvxy,
      ratModP_div hp ux vx hnvx, ratModP_div hp uy vy hnvy]
    push_cast
    field_simp [hvx_z, hvy_z]

private lemma ratModPHom_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) :
    ratModPHom p hp (z : localIntSubring p hp) = (z : ZMod p) :=
  map_intCast (ratModPHom p hp) z

private lemma inLocalSquareClass_of_ratModPHom_isSquare {p : ℕ} (hp : p.Prime)
    (x : localIntSubring p hp) (hne : ratModPHom p hp x ≠ 0)
    (hsq : IsSquare (ratModPHom p hp x)) :
    InLocalSquareClass p x.1 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases x.2 with ⟨u, v, hnv, hvz, hxEq⟩
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  have hv_z : (v : ZMod p) ≠ 0 := fun h0 =>
    hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h0)
  have hmod : ratModPHom p hp x = (u : ZMod p) * ((v : ZMod p))⁻¹ := by
    change ratModP p x.1 = _
    rw [hxEq, ratModP_div hp u v hnv]
  have hu_z : (u : ZMod p) ≠ 0 := by
    intro h0; apply hne; rw [hmod, h0, zero_mul]
  have hnu : ¬ ((p : ℤ) ∣ u) := fun hd =>
    hu_z ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hd)
  refine ⟨1 / (v : ℚ), u * v, one_div_ne_zero hv_q,
    fun hd => (int_prime_dvd_mul hp hd).elim hnu hnv, ?_, ?_⟩
  · rcases hsq with ⟨s, hs⟩
    refine ⟨s * (v : ZMod p), ?_⟩
    rw [hmod] at hs
    push_cast
    calc (u : ZMod p) * (v : ZMod p)
        = ((u : ZMod p) * ((v : ZMod p))⁻¹) * ((v : ZMod p) * (v : ZMod p)) := by
            field_simp [hv_z]
      _ = (s * s) * ((v : ZMod p) * (v : ZMod p)) := by rw [hs]
      _ = (s * (v : ZMod p)) * (s * (v : ZMod p)) := by ring
  · rw [hxEq]; push_cast; field_simp [hv_q]

private lemma isLocalInt_unit_of_ratModPHom_ne_zero {p : ℕ} (hp : p.Prime)
    (x : localIntSubring p hp) (hne : ratModPHom p hp x ≠ 0) :
    ∃ u v : ℤ, ¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ x.1 = (u : ℚ) / (v : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases x.2 with ⟨u, v, hnv, _, hxEq⟩
  have hmod : ratModPHom p hp x = (u : ZMod p) * ((v : ZMod p))⁻¹ := by
    change ratModP p x.1 = _
    rw [hxEq, ratModP_div hp u v hnv]
  have hu_z : (u : ZMod p) ≠ 0 := by
    intro h0; apply hne; rw [hmod, h0, zero_mul]
  have hnu : ¬ ((p : ℤ) ∣ u) := fun hd =>
    hu_z ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr hd)
  exact ⟨u, v, hnu, hnv, hxEq⟩

/-! ### Elementary Schur Prime-Divisor Lemma -/

/-- **Schur's Prime-Divisor Lemma for Integer Polynomials**:
For every `g ∈ ℤ[X]` with `2 ≤ g.natDegree` and `g.coeff 0 ≠ 0`, every `M_bad > 0`, and every
threshold `N0 : ℕ`, there exist an odd prime `p > N0` with `¬ (p ∣ M_bad)` and an element
`t0 ∈ ZMod p` such that `g` vanishes at `t0` modulo `p`. -/
lemma exists_prime_root_of_nonconstant_int_poly
    (g : Polynomial ℤ) (hdeg : 2 ≤ g.natDegree) (hc0 : g.coeff 0 ≠ 0)
    (M_bad : ℕ) (hM_pos : 0 < M_bad) (N0 : ℕ) :
    ∃ (p : ℕ) (t0 : ZMod p), p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ ¬ (p ∣ M_bad) ∧
      Polynomial.eval₂ (Int.castRingHom (ZMod p)) t0 g = 0 := by
  let c0 : ℤ := g.coeff 0
  have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlead_ne : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let h : Polynomial ℤ :=
    ∑ i ∈ Finset.range g.natDegree,
      Polynomial.C (g.coeff (i + 1) * c0 ^ i) * Polynomial.X ^ i
  let F : Polynomial ℤ := Polynomial.C 1 + Polynomial.X * h
  have hF_eval : ∀ m : ℤ, g.eval (c0 * m) = c0 * F.eval m := by
    intro m
    rw [Polynomial.eval_eq_sum_range (p := g)]
    rw [Finset.sum_range_succ']
    dsimp [F, h, c0]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_pow]
    have hsum :
        (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1) * (g.coeff 0 * m) ^ (i + 1)) =
          g.coeff 0 * (m * ∑ i ∈ Finset.range g.natDegree,
            g.coeff (i + 1) * g.coeff 0 ^ i * m ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pow_succ, mul_pow]; ring
    rw [hsum]; ring
  -- Check `F.coeff g.natDegree ≠ 0` (since `2 ≤ g.natDegree`):
  have hF_top : F.coeff g.natDegree ≠ 0 := by
    have hd_eq : (g.natDegree - 1) + 1 = g.natDegree := by omega
    have h1 : F.coeff ((g.natDegree - 1) + 1) = h.coeff (g.natDegree - 1) := by
      dsimp [F]
      rw [Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega)), zero_add,
        mul_comm Polynomial.X h, Polynomial.coeff_mul_X]
    rw [hd_eq] at h1
    rw [h1]
    dsimp [h]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [ite_eq_left_iff.mpr (fun hnm => absurd (Finset.mem_range.mpr (by omega)) hnm), hd_eq]
    exact mul_ne_zero hlead_ne (pow_ne_zero _ hc0)
  have hF_ne : F ≠ 0 := fun h0 => hF_top (by rw [h0, Polynomial.coeff_zero])
  have hFm1_ne : F - Polynomial.C 1 ≠ 0 := by
    intro h0
    apply hF_top
    have hc := congrArg (fun P : Polynomial ℤ => P.coeff g.natDegree) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr (fun hz => absurd hz (by omega)), sub_zero] at hc
    exact hc
  have hFp1_ne : F + Polynomial.C 1 ≠ 0 := by
    intro h0
    apply hF_top
    have hc := congrArg (fun P : Polynomial ℤ => P.coeff g.natDegree) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr (fun hz => absurd hz (by omega)), add_zero] at hc
    exact hc
  classical
  let badRoots : Finset ℤ :=
    F.roots.toFinset ∪ (F - Polynomial.C 1).roots.toFinset ∪ (F + Polynomial.C 1).roots.toFinset
  let B : ℕ := 2 * M_bad * Nat.factorial (N0 + 1)
  have hB_pos : 0 < B :=
    Nat.mul_pos (Nat.mul_pos (by decide) hM_pos) (Nat.factorial_pos (N0 + 1))
  let K : ℕ := (badRoots.image Int.natAbs).sup id + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let m : ℤ := ((K * B : ℕ) : ℤ)
  have hm_not_bad : m ∉ badRoots := by
    intro hmem
    have hle : m.natAbs ≤ (badRoots.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hmem)
    have hm_abs : m.natAbs = K * B := Int.natAbs_natCast (K * B)
    rw [hm_abs] at hle
    have hKB : K ≤ K * B := Nat.le_mul_of_pos_right K hB_pos
    dsimp [K] at hle hKB
    omega
  have hFm_ne0 : F.eval m ≠ 0 := fun h0 =>
    hm_not_bad (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF_ne).mpr h0))))))
  have hFm_ne1 : F.eval m ≠ 1 := by
    intro h1
    have hroot : (F - Polynomial.C 1).IsRoot m := by
      change (F - Polynomial.C 1).eval m = 0
      rw [Polynomial.eval_sub, Polynomial.eval_C, h1, sub_self]
    exact hm_not_bad (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hFm1_ne).mpr hroot))))))
  have hFm_neneg1 : F.eval m ≠ -1 := by
    intro hn1
    have hroot : (F + Polynomial.C 1).IsRoot m := by
      change (F + Polynomial.C 1).eval m = 0
      rw [Polynomial.eval_add, Polynomial.eval_C, hn1, neg_add_cancel]
    exact hm_not_bad (Finset.mem_union.mpr (Or.inr
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hFp1_ne).mpr hroot))))
  have habs_ge2 : 2 ≤ (F.eval m).natAbs := by
    have hne0 : (F.eval m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hFm_ne0
    have hne1 : (F.eval m).natAbs ≠ 1 := by
      intro h1
      rcases Int.natAbs_eq (F.eval m) with hpos | hneg
      · apply hFm_ne1; rw [hpos, h1]; simp
      · apply hFm_neneg1; rw [hneg, h1]; simp
    omega
  let p : ℕ := (F.eval m).natAbs.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_abs : p ∣ (F.eval m).natAbs := Nat.minFac_dvd _
  have hp_dvd_Fm : (p : ℤ) ∣ F.eval m := Int.ofNat_dvd_left.mpr hp_dvd_abs
  have hp_not_dvd_B : ¬ (p ∣ B) := by
    intro hdB
    have hpm : (p : ℤ) ∣ m := by
      dsimp [m]
      exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hdB K)
    have hF_def : F.eval m = 1 + m * h.eval m := by
      dsimp [F]; simp
    have hd1 : (p : ℤ) ∣ 1 := by
      have hid : (1 : ℤ) = F.eval m - m * h.eval m := by rw [hF_def]; ring
      rw [hid]
      exact dvd_sub hp_dvd_Fm (dvd_mul_of_dvd_left hpm _)
    exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp hd1)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    apply hp_not_dvd_B
    rw [h2]; dsimp [B]
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 M_bad) _
  have hp_gt : N0 < p := by
    by_contra hle
    push Not at hle
    apply hp_not_dvd_B
    have hd_fact : p ∣ Nat.factorial (N0 + 1) :=
      Nat.dvd_factorial hp_prime.pos (by omega)
    dsimp [B]
    exact dvd_mul_of_dvd_right hd_fact _
  have hp_not_M : ¬ (p ∣ M_bad) := by
    intro hdM
    apply hp_not_dvd_B
    dsimp [B]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdM 2) _
  have hp_dvd_g : (p : ℤ) ∣ g.eval (c0 * m) := by
    rw [hF_eval m]
    exact dvd_mul_of_dvd_right hp_dvd_Fm c0
  refine ⟨p, ((c0 * m : ℤ) : ZMod p), hp_prime, hp_ne2, hp_gt, hp_not_M, ?_⟩
  have hev_hom :
      Polynomial.eval₂ (Int.castRingHom (ZMod p)) ((c0 * m : ℤ) : ZMod p) g =
        ((g.eval (c0 * m) : ℤ) : ZMod p) := by
    simpa using (Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (c0 * m)).symm
  rw [hev_hom]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_g

/-! ### Galois Splitting-Field Completely-Split Prime Generator -/

/-- Product of all coefficient denominators of `P ∈ ℚ[X]`. -/
private noncomputable def polyDenProd (P : Polynomial ℚ) : ℕ :=
  ∏ i ∈ P.support, (P.coeff i).den

private lemma polyDenProd_pos (P : Polynomial ℚ) : 0 < polyDenProd P :=
  Finset.prod_pos (fun i _ => (P.coeff i).den_pos)

private lemma coeff_isLocalInt_of_not_dvd_polyDenProd {p : ℕ} (hp : p.Prime)
    (P : Polynomial ℚ) (hnd : ¬ (p ∣ polyDenProd P)) (k : ℕ) :
    IsLocalInt p (P.coeff k) := by
  classical
  by_cases hk : k ∈ P.support
  · apply (isLocalInt_iff_not_dvd_den hp (P.coeff k)).mpr
    intro hd
    exact hnd (dvd_trans hd (Finset.dvd_prod_of_mem (fun i => (P.coeff i).den) hk))
  · rw [Polynomial.notMem_support_iff.mp hk]
    exact (localIntSubring p hp).zero_mem

private noncomputable def liftLocalIntPoly (p : ℕ) (hp : p.Prime) (P : Polynomial ℚ)
    (hP : ∀ k : ℕ, IsLocalInt p (P.coeff k)) : Polynomial (localIntSubring p hp) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ⟨P.coeff k, hP k⟩ * Polynomial.X ^ k

private lemma liftLocalIntPoly_map_subtype (p : ℕ) (hp : p.Prime) (P : Polynomial ℚ)
    (hP : ∀ k : ℕ, IsLocalInt p (P.coeff k)) :
    (liftLocalIntPoly p hp P hP).map (localIntSubring p hp).subtype = P := by
  dsimp [liftLocalIntPoly]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Subring.coe_subtype]
  exact (Polynomial.as_sum_range_C_mul_X_pow P).symm

/-- Integer polynomial obtained by multiplying `P ∈ ℚ[X]` by `polyDenProd P`. -/
private noncomputable def clearDenPoly (P : Polynomial ℚ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((P.coeff k).num * ((polyDenProd P / (P.coeff k).den : ℕ) : ℤ)) *
      Polynomial.X ^ k

private lemma clearDenPoly_map_rat (P : Polynomial ℚ) :
    (clearDenPoly P).map (Int.castRingHom ℚ) =
      Polynomial.C (polyDenProd P : ℚ) * P := by
  classical
  have hrhs_expand :
      Polynomial.C (polyDenProd P : ℚ) * P =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (polyDenProd P : ℚ) * (Polynomial.C (P.coeff k) * Polynomial.X ^ k) := by
    rw [← Finset.mul_sum, ← Polynomial.as_sum_range_C_mul_X_pow P]
  rw [hrhs_expand]
  dsimp [clearDenPoly]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hdvd : (P.coeff k).den ∣ polyDenProd P := by
    by_cases hk : k ∈ P.support
    · exact Finset.dvd_prod_of_mem (fun i => (P.coeff i).den) hk
    · simp [Polynomial.notMem_support_iff.mp hk]
  have hmul_nat : (P.coeff k).den * (polyDenProd P / (P.coeff k).den) = polyDenProd P :=
    Nat.mul_div_cancel' hdvd
  have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_nz
  have hcoeff_eq :
      (((P.coeff k).num * ((polyDenProd P / (P.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) =
        (polyDenProd P : ℚ) * P.coeff k := by
    push_cast
    have hnat_q : ((P.coeff k).den : ℚ) * ((polyDenProd P / (P.coeff k).den : ℕ) : ℚ) =
        (polyDenProd P : ℚ) := by exact_mod_cast hmul_nat
    have hrat := Rat.num_div_den (P.coeff k)
    calc ((P.coeff k).num : ℚ) * ((polyDenProd P / (P.coeff k).den : ℕ) : ℚ)
        = (((P.coeff k).num : ℚ) / ((P.coeff k).den : ℚ)) *
            (((P.coeff k).den : ℚ) * ((polyDenProd P / (P.coeff k).den : ℕ) : ℚ)) := by
          field_simp [hden_ne]
      _ = P.coeff k * (polyDenProd P : ℚ) := by rw [hrat, hnat_q]
      _ = (polyDenProd P : ℚ) * P.coeff k := mul_comm _ _
  rw [← mul_assoc, ← Polynomial.C_mul]
  exact congrArg (fun c : ℚ => Polynomial.C c * Polynomial.X ^ k) hcoeff_eq

private lemma monic_multiset_prod {K : Type*} [CommRing K] (M : Multiset (Polynomial K))
    (hM : ∀ q ∈ M, q.Monic) : M.prod.Monic := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hM a (Multiset.mem_cons_self a s)).mul
      (ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq)))

private lemma eval_multiset_prod {K : Type*} [CommRing K] (M : Multiset (Polynomial K)) (x : K) :
    M.prod.eval x = (M.map (Polynomial.eval x)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma eval_list_prod {K : Type*} [CommRing K] (L : List (Polynomial K)) (x : K) :
    L.prod.eval x = (L.map (Polynomial.eval x)).prod := by
  induction L with
  | nil => simp
  | cons a s ih => simp [ih]

/-- Factorization of a nonzero integer polynomial `f ∈ ℤ[X]` over `ℚ[X]` into its leading
coefficient times the product of its monic irreducible normalized factors. -/
private lemma int_poly_eq_C_leadingCoeff_mul_normalizedFactors_prod
    (f : Polynomial ℤ) (hf : f ≠ 0) :
    let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
    let nf : Multiset (Polynomial ℚ) := UniqueFactorizationMonoid.normalizedFactors fQ
    fQ = Polynomial.C (f.leadingCoeff : ℚ) * nf.prod ∧
      (∀ q ∈ nf, Irreducible q ∧ q.Monic ∧ 1 ≤ q.natDegree) := by
  classical
  dsimp only
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_ne : fQ ≠ 0 :=
    Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ)) |>.mpr hf
  let nf : Multiset (Polynomial ℚ) := UniqueFactorizationMonoid.normalizedFactors fQ
  have hnf_props : ∀ q ∈ nf, Irreducible q ∧ q.Monic ∧ 1 ≤ q.natDegree := by
    intro q hq
    have hirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hq_ne : q ≠ 0 := hirr.ne_zero
    have hmon : q.Monic :=
      (Polynomial.normalize_eq_self_iff_monic hq_ne).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor q hq)
    have hdeg1 : 1 ≤ q.natDegree := by
      by_contra hlt
      have hd0 : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc1 : q.coeff 0 = 1 := by
        have := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hd0] at this
      rw [hqC, hc1, map_one] at hirr
      exact hirr.not_isUnit isUnit_one
    exact ⟨hirr, hmon, hdeg1⟩
  have hprod_monic : nf.prod.Monic := monic_multiset_prod nf (fun q hq => (hnf_props q hq).2.1)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hfQ_ne
  have hu_deg0 : (u : Polynomial ℚ).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_eq : (u : Polynomial ℚ) = Polynomial.C ((u : Polynomial ℚ).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
  have hfQ_lead : fQ.leadingCoeff = (f.leadingCoeff : ℚ) := by
    dsimp [fQ]
    exact Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) f
  have hlead_eq : ((u : Polynomial ℚ).coeff 0) = (f.leadingCoeff : ℚ) := by
    have hdeg_fQ : nf.prod.natDegree = fQ.natDegree := by
      have hd := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul hprod_monic.ne_zero u.ne_zero, hu_deg0, add_zero] at hd
      exact hd
    have h1 := congrArg (fun P : Polynomial ℚ => P.coeff nf.prod.natDegree) hu
    rw [hu_eq, Polynomial.coeff_mul_C] at h1
    have hmon_top : nf.prod.coeff nf.prod.natDegree = 1 := hprod_monic.leadingCoeff
    rw [hmon_top, one_mul, hdeg_fQ] at h1
    exact h1.trans hfQ_lead
  refine ⟨?_, hnf_props⟩
  calc fQ = nf.prod * (u : Polynomial ℚ) := hu.symm
    _ = Polynomial.C (f.leadingCoeff : ℚ) * nf.prod := by
        rw [hu_eq, hlead_eq, mul_comm]

/-- Existence of a root in a field when a monic polynomial of positive degree splits. -/
private lemma exists_root_of_splits_of_pos_natDegree {K : Type*} [Field K]
    {P : Polynomial K} (hsp : P.Splits) (hdeg : 1 ≤ P.natDegree) :
    ∃ r : K, P.eval r = 0 := by
  have hcard : P.roots.card = P.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsp).symm
  have hne : P.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  exact ⟨r, by simpa using (Polynomial.mem_roots hP_ne).mp hr⟩

/-- **Stage A (Galois Splitting-Field Polynomial Witness Extraction)**:
Extracts a primitive minimal polynomial `μ ∈ ℚ[X]` (`2 ≤ μ.natDegree`, `μ.coeff 0 ≠ 0`) together
with concrete `ℚ[X]` witness and quotient polynomials realizing `-1`, all leading coefficients of
`f ∈ ℱ`, all roots of `q ∈ S_irred`, and all pairwise root differences and their inverses modulo `μ`,
completely eliminating `SplittingField` types from downstream `ZMod p` reduction. -/
private lemma exists_galois_polynomial_witnesses_for_finset
    (ℱ : Finset (Polynomial ℤ)) (hℱ : ∀ f ∈ ℱ, f ≠ 0) :
    ∃ (S_irred : Finset (Polynomial ℚ))
      (μ Wi Hi : Polynomial ℚ)
      (Wγ Hγ : Polynomial ℤ → Polynomial ℚ)
      (rootPolys : Polynomial ℚ → List (Polynomial ℚ))
      (HQ : Polynomial ℚ → ℕ → Polynomial ℚ)
      (Wδ Hδ Winv Hinv : Polynomial ℚ → Polynomial ℚ → Polynomial ℚ),
      (∀ f ∈ ℱ, ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ)),
        q ∈ S_irred) ∧
      (∀ q ∈ S_irred, q.Monic ∧ 1 ≤ q.natDegree ∧
        (rootPolys q).length = q.natDegree ∧ (rootPolys q).Nodup) ∧
      (∀ q1 ∈ S_irred, ∀ q2 ∈ S_irred, q1 ≠ q2 →
        ∀ W ∈ rootPolys q1, W ∉ rootPolys q2) ∧
      2 ≤ μ.natDegree ∧ μ.coeff 0 ≠ 0 ∧
      Wi ^ 2 + 1 = μ * Hi ∧
      (∀ f ∈ ℱ, Wγ f ^ 2 - Polynomial.C (f.leadingCoeff : ℚ) = μ * Hγ f) ∧
      (∀ q ∈ S_irred,
        let Q_lift : Polynomial (Polynomial ℚ) :=
          ((rootPolys q).map (fun W => Polynomial.X - Polynomial.C W)).prod -
            q.map (Polynomial.C : ℚ →+* Polynomial ℚ)
        ∀ m : ℕ, Q_lift.coeff m = μ * HQ q m) ∧
      (∀ q1 ∈ S_irred, ∀ q2 ∈ S_irred,
        ∀ W1 ∈ rootPolys q1, ∀ W2 ∈ rootPolys q2, W1 ≠ W2 →
          Wδ W1 W2 ^ 2 - (W1 - W2) = μ * Hδ W1 W2 ∧
          Winv W1 W2 * (W1 - W2) - 1 = μ * Hinv W1 W2) := by
  classical
  let S_irred : Finset (Polynomial ℚ) :=
    ℱ.biUnion (fun f =>
      (UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset)
  have hS_mem : ∀ f ∈ ℱ,
      ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ)),
        q ∈ S_irred := by
    intro f hf q hq
    exact Finset.mem_biUnion.mpr ⟨f, hf, Multiset.mem_toFinset.mpr hq⟩
  have hS_props : ∀ q ∈ S_irred, Irreducible q ∧ q.Monic ∧ 1 ≤ q.natDegree := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨f, hf, hq_nf⟩
    exact (int_poly_eq_C_leadingCoeff_mul_normalizedFactors_prod f (hℱ f hf)).2
      q (Multiset.mem_toFinset.mp hq_nf)
  let P₁ : Polynomial ℚ := ∏ q ∈ S_irred, q
  have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS_props q hq).1.ne_zero)
  let E₁ := Polynomial.SplittingField P₁
  have hq_splits_E₁ : ∀ q ∈ S_irred, (q.map (algebraMap ℚ E₁)).Splits := by
    intro q hq
    exact Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits P₁)
      (Polynomial.map_ne_zero hP₁_ne)
      (Polynomial.map_dvd (algebraMap ℚ E₁) (Finset.dvd_prod_of_mem _ hq))
  let rootsE₁ (q : Polynomial ℚ) : List E₁ := ((q.map (algebraMap ℚ E₁)).roots).toList
  have hrootsE₁_spec : ∀ q ∈ S_irred,
      (rootsE₁ q).length = q.natDegree ∧ (rootsE₁ q).Nodup ∧
      q.map (algebraMap ℚ E₁) = ((rootsE₁ q).map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    intro q hq
    obtain ⟨hirr, hmon, _⟩ := hS_props q hq
    have hsp := hq_splits_E₁ q hq
    have hmon_map : (q.map (algebraMap ℚ E₁)).Monic := hmon.map (algebraMap ℚ E₁)
    have hlen : (rootsE₁ q).length = q.natDegree := by
      dsimp [rootsE₁]
      rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsp,
        hmon.natDegree_map (algebraMap ℚ E₁)]
    have hnodup : (rootsE₁ q).Nodup := by
      dsimp [rootsE₁]
      exact Multiset.coe_nodup.mp (by
        rw [Multiset.coe_toList]
        exact Polynomial.nodup_roots hirr.separable.map)
    have hprod : q.map (algebraMap ℚ E₁) =
        ((rootsE₁ q).map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      have h1 := Polynomial.Splits.eq_prod_roots_of_monic hsp hmon_map
      dsimp [rootsE₁]
      rw [← Multiset.coe_toList (q.map (algebraMap ℚ E₁)).roots] at h1
      simpa using h1
    exact ⟨hlen, hnodup, hprod⟩
  have hrootsE₁_disjoint : ∀ q1 ∈ S_irred, ∀ q2 ∈ S_irred, q1 ≠ q2 →
      ∀ r ∈ rootsE₁ q1, r ∉ rootsE₁ q2 := by
    intro q1 hq1 q2 hq2 hne r hr1 hr2
    obtain ⟨hirr1, hmon1, _⟩ := hS_props q1 hq1
    obtain ⟨hirr2, hmon2, _⟩ := hS_props q2 hq2
    have hne1 : q1.map (algebraMap ℚ E₁) ≠ 0 := (hmon1.map _).ne_zero
    have hne2 : q2.map (algebraMap ℚ E₁) ≠ 0 := (hmon2.map _).ne_zero
    have hev1 : Polynomial.aeval r q1 = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne1).mp (Multiset.mem_toList.mp hr1)
    have hev2 : Polynomial.aeval r q2 = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne2).mp (Multiset.mem_toList.mp hr2)
    have hmin1 : q1 = minpoly ℚ r := minpoly.eq_of_irreducible_of_monic hirr1 hev1 hmon1
    have hmin2 : q2 = minpoly ℚ r := minpoly.eq_of_irreducible_of_monic hirr2 hev2 hmon2
    exact hne (hmin1.trans hmin2.symm)
  let allRoots : Finset E₁ := S_irred.biUnion (fun q => (rootsE₁ q).toFinset)
  let G_i : Polynomial E₁ := Polynomial.X ^ 2 + 1
  let G_lead : Polynomial E₁ :=
    ∏ f ∈ ℱ, (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ E₁ (f.leadingCoeff : ℚ)))
  let G_diff : Polynomial E₁ :=
    ∏ r1 ∈ allRoots, ∏ r2 ∈ allRoots.erase r1, (Polynomial.X ^ 2 - Polynomial.C (r1 - r2))
  let G_sq : Polynomial E₁ := G_i * G_lead * G_diff
  have hquad_monic : ∀ c : E₁, (Polynomial.X ^ 2 - Polynomial.C c).Monic :=
    fun c => Polynomial.monic_X_pow_sub_C c (by decide : 2 ≠ 0)
  have hquad_deg : ∀ c : E₁, (Polynomial.X ^ 2 - Polynomial.C c).natDegree = 2 :=
    fun c => Polynomial.natDegree_X_pow_sub_C (n := 2) (r := c)
  have hGi_monic : G_i.Monic := by
    have : G_i = Polynomial.X ^ 2 - Polynomial.C (-1 : E₁) := by
      dsimp [G_i]; simp [sub_neg_eq_add]
    rw [this]; exact hquad_monic (-1)
  have hGsq_ne : G_sq ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hGi_monic.ne_zero ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr (fun f _ => (hquad_monic _).ne_zero)
    · exact Finset.prod_ne_zero_iff.mpr (fun r1 _ =>
        Finset.prod_ne_zero_iff.mpr (fun r2 _ => (hquad_monic _).ne_zero))
  let E₂ := Polynomial.SplittingField G_sq
  have : FiniteDimensional ℚ E₂ := Module.Finite.trans (R := ℚ) E₁ E₂
  have hex_sqrt_E₂ : ∀ c : E₁, (Polynomial.X ^ 2 - Polynomial.C c) ∣ G_sq →
      ∃ β : E₂, β ^ 2 = algebraMap E₁ E₂ c := by
    intro c hdvd
    have hsp : ((Polynomial.X ^ 2 - Polynomial.C c).map (algebraMap E₁ E₂)).Splits :=
      Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits G_sq)
        (Polynomial.map_ne_zero hGsq_ne) (Polynomial.map_dvd (algebraMap E₁ E₂) hdvd)
    have hdeg2 : ((Polynomial.X ^ 2 - Polynomial.C c).map (algebraMap E₁ E₂)).natDegree = 2 := by
      rw [(hquad_monic c).natDegree_map, hquad_deg c]
    obtain ⟨β, hβ⟩ := exists_root_of_splits_of_pos_natDegree hsp (by omega)
    refine ⟨β, ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hβ
    exact sub_eq_zero.mp hβ
  obtain ⟨iE, hiE⟩ : ∃ iE : E₂, iE ^ 2 = -1 := by
    have hdvd : (Polynomial.X ^ 2 - Polynomial.C (-1 : E₁)) ∣ G_sq := by
      have heq : Polynomial.X ^ 2 - Polynomial.C (-1 : E₁) = G_i := by
        dsimp [G_i]; simp [sub_neg_eq_add]
      rw [heq]; exact ⟨G_lead * G_diff, by dsimp [G_sq]; ring⟩
    obtain ⟨β, hβ⟩ := hex_sqrt_E₂ (-1) hdvd
    exact ⟨β, by simpa using hβ⟩
  have hex_lead_sqrt : ∀ f : Polynomial ℤ, ∃ γ : E₂,
      f ∈ ℱ → γ ^ 2 = algebraMap ℚ E₂ (f.leadingCoeff : ℚ) := by
    intro f
    by_cases hf : f ∈ ℱ
    · have hdvd1 : (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ E₁ (f.leadingCoeff : ℚ))) ∣ G_lead :=
        Finset.dvd_prod_of_mem _ hf
      have hdvd : (Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ E₁ (f.leadingCoeff : ℚ))) ∣ G_sq :=
        dvd_trans hdvd1 ⟨G_i * G_diff, by dsimp [G_sq]; ring⟩
      obtain ⟨γ, hγ⟩ := hex_sqrt_E₂ _ hdvd
      rw [← IsScalarTower.algebraMap_apply ℚ E₁ E₂] at hγ
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hf⟩
  have hex_diff_sqrt : ∀ r1 r2 : E₁, ∃ δ : E₂,
      r1 ∈ allRoots → r2 ∈ allRoots → r1 ≠ r2 →
        δ ^ 2 = algebraMap E₁ E₂ r1 - algebraMap E₁ E₂ r2 := by
    intro r1 r2
    by_cases h1 : r1 ∈ allRoots
    · by_cases h2 : r2 ∈ allRoots.erase r1
      · have hdvd2 : (Polynomial.X ^ 2 - Polynomial.C (r1 - r2)) ∣
            ∏ r' ∈ allRoots.erase r1, (Polynomial.X ^ 2 - Polynomial.C (r1 - r')) :=
          Finset.dvd_prod_of_mem _ h2
        have hdvd1 : (Polynomial.X ^ 2 - Polynomial.C (r1 - r2)) ∣ G_diff :=
          dvd_trans hdvd2 (Finset.dvd_prod_of_mem _ h1)
        have hdvd : (Polynomial.X ^ 2 - Polynomial.C (r1 - r2)) ∣ G_sq :=
          dvd_trans hdvd1 ⟨G_i * G_lead, by dsimp [G_sq]; ring⟩
        obtain ⟨δ, hδ⟩ := hex_sqrt_E₂ _ hdvd
        exact ⟨δ, fun _ _ _ => by simpa [map_sub] using hδ⟩
      · exact ⟨0, fun _ hr2 hne => absurd (Finset.mem_erase.mpr ⟨hne.symm, hr2⟩) h2⟩
    · exact ⟨0, fun hr1 _ _ => absurd hr1 h1⟩
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element ℚ E₂
  have : Algebra.IsAlgebraic ℚ E₂ := Algebra.IsAlgebraic.of_finite ℚ E₂
  have hα_alg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have hα_int : IsIntegral ℚ α := hα_alg.isIntegral
  have hadj_top : Algebra.adjoin ℚ ({α} : Set E₂) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_alg, hα_top]
    rfl
  have hex_poly : ∀ z : E₂, ∃ W : Polynomial ℚ, Polynomial.aeval α W = z := by
    intro z
    have hz : z ∈ Algebra.adjoin ℚ ({α} : Set E₂) := by rw [hadj_top]; trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hz
  let W_of (z : E₂) : Polynomial ℚ := Classical.choose (hex_poly z)
  have hW_of (z : E₂) : Polynomial.aeval α (W_of z) = z := Classical.choose_spec (hex_poly z)
  let μ : Polynomial ℚ := minpoly ℚ α
  have hμ_monic : μ.Monic := minpoly.monic hα_int
  have hμ_irred : Irreducible μ := minpoly.irreducible hα_int
  have hμ_deg_ge2 : 2 ≤ μ.natDegree := by
    by_contra hlt
    have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hα_int
    have hd1 : μ.natDegree = 1 := by omega
    have hμ_lin : μ = Polynomial.X + Polynomial.C (μ.coeff 0) := by
      rw [Polynomial.as_sum_range_C_mul_X_pow μ, hd1]
      simp [Finset.sum_range_succ]
      have h1 : μ.coeff 1 = 1 := by
        have := hμ_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hd1] at this
      rw [h1]; simp; ring
    have hα_eq : α = algebraMap ℚ E₂ (-μ.coeff 0) := by
      have h0 : Polynomial.aeval α μ = 0 := minpoly.aeval ℚ α
      rw [hμ_lin] at h0
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h0
    have hiE_rat : ∃ q0 : ℚ, algebraMap ℚ E₂ q0 = iE := by
      refine ⟨(W_of iE).eval (-μ.coeff 0), ?_⟩
      have h1 := hW_of iE
      rw [hα_eq, Polynomial.aeval_algebraMap_apply] at h1
      exact h1
    rcases hiE_rat with ⟨q0, hq0⟩
    have hq0_sq : q0 ^ 2 = -1 := by
      apply (algebraMap ℚ E₂).injective
      rw [map_pow, map_neg, map_one, hq0, hiE]
    nlinarith [sq_nonneg q0]
  have hμ_c0_ne : μ.coeff 0 ≠ 0 := by
    intro hc0
    have hXdvd : Polynomial.X ∣ μ := Polynomial.X_dvd_iff.mpr hc0
    rcases hμ_irred.dvd_iff.mp hXdvd with hX_unit | hμ_assoc
    · exact Polynomial.not_isUnit_X hX_unit
    · rcases hμ_assoc with ⟨u, hu⟩
      have hdu : (u : Polynomial ℚ).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hdμ : μ.natDegree = 1 := by
        have hdeg_eq := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hμ_irred.ne_zero u.ne_zero,
          Polynomial.natDegree_X, hdu] at hdeg_eq
        omega
      omega
  let Wi : Polynomial ℚ := W_of iE
  have hWi_dvd : μ ∣ (Wi ^ 2 + 1) := by
    apply minpoly.dvd ℚ α
    simp [Wi, hW_of, hiE]
  let Hi : Polynomial ℚ := Classical.choose hWi_dvd
  have hHi : Wi ^ 2 + 1 = μ * Hi := Classical.choose_spec hWi_dvd
  let Wγ (f : Polynomial ℤ) : Polynomial ℚ := W_of (Classical.choose (hex_lead_sqrt f))
  have hWγ_dvd : ∀ f : Polynomial ℤ, ∃ H : Polynomial ℚ,
      f ∈ ℱ → Wγ f ^ 2 - Polynomial.C (f.leadingCoeff : ℚ) = μ * H := by
    intro f
    by_cases hf : f ∈ ℱ
    · have hdvd : μ ∣ (Wγ f ^ 2 - Polynomial.C (f.leadingCoeff : ℚ)) := by
        apply minpoly.dvd ℚ α
        have hγ_sq := (Classical.choose_spec (hex_lead_sqrt f)) hf
        rw [map_sub, map_pow, Polynomial.aeval_C]
        dsimp [Wγ]
        rw [hW_of, hγ_sq, sub_self]
      exact ⟨Classical.choose hdvd, fun _ => Classical.choose_spec hdvd⟩
    · exact ⟨0, fun h => absurd h hf⟩
  let Hγ (f : Polynomial ℤ) : Polynomial ℚ := Classical.choose (hWγ_dvd f)
  let Wr (r : E₁) : Polynomial ℚ := W_of (algebraMap E₁ E₂ r)
  have hWr_inj : Function.Injective Wr := by
    intro r1 r2 heq
    apply (algebraMap E₁ E₂).injective
    have h1 := hW_of (algebraMap E₁ E₂ r1)
    have h2 := hW_of (algebraMap E₁ E₂ r2)
    change Polynomial.aeval α (Wr r1) = _ at h1
    change Polynomial.aeval α (Wr r2) = _ at h2
    rw [← h1, ← h2, heq]
  let rootPolys (q : Polynomial ℚ) : List (Polynomial ℚ) := (rootsE₁ q).map Wr
  let Q_lift_of (q : Polynomial ℚ) : Polynomial (Polynomial ℚ) :=
    ((rootPolys q).map (fun W => Polynomial.X - Polynomial.C W)).prod -
      q.map (Polynomial.C : ℚ →+* Polynomial ℚ)
  have hQ_coeff_ex : ∀ (q : Polynomial ℚ) (m : ℕ), ∃ H : Polynomial ℚ,
      q ∈ S_irred → (Q_lift_of q).coeff m = μ * H := by
    intro q m
    by_cases hq : q ∈ S_irred
    · have hdvd : μ ∣ (Q_lift_of q).coeff m := by
        apply minpoly.dvd ℚ α
        let φ : Polynomial ℚ →+* E₂ := (Polynomial.aeval α).toRingHom
        have hmap_zero : (Q_lift_of q).map φ = 0 := by
          dsimp [Q_lift_of, rootPolys]
          rw [Polynomial.map_sub, List.map_map, Polynomial.map_list_prod, List.map_map]
          have hlhs :
              List.map ((Polynomial.map φ) ∘ ((fun W => Polynomial.X - Polynomial.C W) ∘ Wr))
                  (rootsE₁ q) =
                List.map (fun r => Polynomial.X - Polynomial.C (algebraMap E₁ E₂ r)) (rootsE₁ q) := by
            refine List.map_congr_left (fun r _ => ?_)
            simp [Function.comp, φ, Wr, hW_of]
          have hrhs : (q.map (Polynomial.C : ℚ →+* Polynomial ℚ)).map φ =
              q.map (algebraMap ℚ E₂) := by
            rw [Polynomial.map_map]
            congr 1
            ext x
            simp [φ]
          have hq_prod_E₂ : q.map (algebraMap ℚ E₂) =
              ((rootsE₁ q).map (fun r => Polynomial.X - Polynomial.C (algebraMap E₁ E₂ r))).prod := by
            have hEq1 := (hrootsE₁_spec q hq).2.2
            have h1 : q.map (algebraMap ℚ E₂) = (q.map (algebraMap ℚ E₁)).map (algebraMap E₁ E₂) := by
              rw [Polynomial.map_map]
              congr 1
            rw [h1, hEq1, Polynomial.map_list_prod, List.map_map]
            congr 1
            refine List.map_congr_left (fun r _ => ?_)
            simp [Function.comp]
          rw [hlhs, hrhs, hq_prod_E₂, sub_self]
        have hcm := congrArg (fun P : Polynomial E₂ => P.coeff m) hmap_zero
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, φ,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hcm
        exact hcm
      exact ⟨Classical.choose hdvd, fun _ => Classical.choose_spec hdvd⟩
    · exact ⟨0, fun h => absurd h hq⟩
  let HQ (q : Polynomial ℚ) (m : ℕ) : Polynomial ℚ := Classical.choose (hQ_coeff_ex q m)
  -- Index difference/inverse witnesses directly by `(W1, W2) : Polynomial ℚ × Polynomial ℚ`:
  have hex_pair_witness : ∀ W1 W2 : Polynomial ℚ,
      ∃ (wδ hδ winv hinv : Polynomial ℚ),
        (∃ r1 ∈ allRoots, Wr r1 = W1) →
        (∃ r2 ∈ allRoots, Wr r2 = W2) →
        W1 ≠ W2 →
        wδ ^ 2 - (W1 - W2) = μ * hδ ∧ winv * (W1 - W2) - 1 = μ * hinv := by
    intro W1 W2
    by_cases h1 : ∃ r1 ∈ allRoots, Wr r1 = W1
    · by_cases h2 : ∃ r2 ∈ allRoots, Wr r2 = W2
      · by_cases hneW : W1 ≠ W2
        · obtain ⟨r1, hr1, hWr1⟩ := h1
          obtain ⟨r2, hr2, hWr2⟩ := h2
          have hne_r : r1 ≠ r2 := fun heq => hneW (by rw [← hWr1, ← hWr2, heq])
          let δ := Classical.choose (hex_diff_sqrt r1 r2)
          have hδ_sq : δ ^ 2 = algebraMap E₁ E₂ r1 - algebraMap E₁ E₂ r2 :=
            (Classical.choose_spec (hex_diff_sqrt r1 r2)) hr1 hr2 hne_r
          let wδ : Polynomial ℚ := W_of δ
          have hdvd_δ : μ ∣ (wδ ^ 2 - (W1 - W2)) := by
            apply minpoly.dvd ℚ α
            rw [← hWr1, ← hWr2]
            simp [wδ, Wr, hW_of, hδ_sq]
          let winv : Polynomial ℚ := W_of ((algebraMap E₁ E₂ (r1 - r2))⁻¹)
          have hdvd_inv : μ ∣ (winv * (W1 - W2) - 1) := by
            apply minpoly.dvd ℚ α
            have hsub_ne : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne_r
            have hne2 : algebraMap E₁ E₂ (r1 - r2) ≠ 0 :=
              (map_ne_zero_iff (algebraMap E₁ E₂) (algebraMap E₁ E₂).injective).mpr hsub_ne
            rw [← hWr1, ← hWr2, map_sub, map_mul, map_sub, map_one]
            dsimp [winv, Wr]
            rw [hW_of, hW_of, hW_of, ← map_sub (algebraMap E₁ E₂),
              inv_mul_cancel₀ hne2, sub_self]
          exact ⟨wδ, Classical.choose hdvd_δ, winv, Classical.choose hdvd_inv,
            fun _ _ _ => ⟨Classical.choose_spec hdvd_δ, Classical.choose_spec hdvd_inv⟩⟩
        · exact ⟨0, 0, 0, 0, fun _ _ h => absurd h hneW⟩
      · exact ⟨0, 0, 0, 0, fun _ h _ => absurd h h2⟩
    · exact ⟨0, 0, 0, 0, fun h _ _ => absurd h h1⟩
  let Wδ (W1 W2 : Polynomial ℚ) : Polynomial ℚ :=
    Classical.choose (hex_pair_witness W1 W2)
  let Hδ (W1 W2 : Polynomial ℚ) : Polynomial ℚ :=
    Classical.choose (Classical.choose_spec (hex_pair_witness W1 W2))
  let Winv (W1 W2 : Polynomial ℚ) : Polynomial ℚ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_pair_witness W1 W2)))
  let Hinv (W1 W2 : Polynomial ℚ) : Polynomial ℚ :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex_pair_witness W1 W2))))
  refine ⟨S_irred, μ, Wi, Hi, Wγ, Hγ, rootPolys, HQ, Wδ, Hδ, Winv, Hinv,
    hS_mem, ?_, ?_, hμ_deg_ge2, hμ_c0_ne, hHi,
    fun f hf => (Classical.choose_spec (hWγ_dvd f)) hf,
    fun q hq m => (Classical.choose_spec (hQ_coeff_ex q m)) hq, ?_⟩
  · intro q hq
    obtain ⟨_, hmon, hdeg1⟩ := hS_props q hq
    obtain ⟨hlen, hnodup, _⟩ := hrootsE₁_spec q hq
    refine ⟨hmon, hdeg1, ?_, ?_⟩
    · dsimp [rootPolys]; rw [List.length_map, hlen]
    · dsimp [rootPolys]; exact hnodup.map hWr_inj
  · intro q1 hq1 q2 hq2 hne W hW1 hW2
    dsimp [rootPolys] at hW1 hW2
    rcases List.mem_map.mp hW1 with ⟨r1, hr1, rfl⟩
    rcases List.mem_map.mp hW2 with ⟨r2, hr2, heq⟩
    have hr_eq : r1 = r2 := hWr_inj heq.symm
    exact hrootsE₁_disjoint q1 hq1 q2 hq2 hne r1 hr1 (hr_eq ▸ hr2)
  · intro q1 hq1 q2 hq2 W1 hW1 W2 hW2 hneW
    dsimp [rootPolys] at hW1 hW2
    rcases List.mem_map.mp hW1 with ⟨r1, hr1, hWr1⟩
    rcases List.mem_map.mp hW2 with ⟨r2, hr2, hWr2⟩
    have hr1_all : r1 ∈ allRoots := Finset.mem_biUnion.mpr ⟨q1, hq1, List.mem_toFinset.mpr hr1⟩
    have hr2_all : r2 ∈ allRoots := Finset.mem_biUnion.mpr ⟨q2, hq2, List.mem_toFinset.mpr hr2⟩
    exact (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex_pair_witness W1 W2)))))
      ⟨r1, hr1_all, hWr1⟩ ⟨r2, hr2_all, hWr2⟩ hneW

/-- Total modular evaluation of `P ∈ ℚ[X]` at `t0 ∈ ZMod p` via `ratModP`. -/
private noncomputable def evalRatPolyModP (p : ℕ) (t0 : ZMod p) (P : Polynomial ℚ) : ZMod p :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ratModP p (P.coeff k) * t0 ^ k

private lemma evalRatPolyModP_eq_eval₂_lift {p : ℕ} (hp : p.Prime) (t0 : ZMod p)
    (P : Polynomial ℚ) (hP : ∀ k : ℕ, IsLocalInt p (P.coeff k)) :
    evalRatPolyModP p t0 P =
      Polynomial.eval₂ (ratModPHom p hp) t0 (liftLocalIntPoly p hp P hP) := by
  dsimp [evalRatPolyModP, liftLocalIntPoly]
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rfl

private lemma liftLocalIntPoly_eq_of_map {p : ℕ} (hp : p.Prime)
    {P : Polynomial ℚ} (hP : ∀ k : ℕ, IsLocalInt p (P.coeff k))
    (R : Polynomial (localIntSubring p hp))
    (hR : R.map (localIntSubring p hp).subtype = P) :
    liftLocalIntPoly p hp P hP = R := by
  apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
  rw [liftLocalIntPoly_map_subtype, hR]

private lemma not_dvd_polyDenProd_of_mem {p : ℕ} {S : Finset (Polynomial ℚ)}
    (hnd : ¬ (p ∣ ∏ P ∈ S, polyDenProd P)) {P : Polynomial ℚ} (hP : P ∈ S) :
    ¬ (p ∣ polyDenProd P) :=
  fun hd => hnd (dvd_trans hd (Finset.dvd_prod_of_mem _ hP))

/-- **Galois Splitting-Field Completely-Split Prime Generator**:
Given any finite set `ℱ` of nonzero integer polynomials and any threshold `N0 : ℕ`, let `S_irred`
be the finite set of all monic irreducible factors over `ℚ` of all `f ∈ ℱ`. There exists an odd
prime `p > N0` (`p % 4 = 1`) such that:
1. `-1` is a square in `ZMod p` (hence `p % 4 = 1`);
2. For every `f ∈ ℱ`, `¬ ((p : ℤ) ∣ f.leadingCoeff)` and `IsSquare (f.leadingCoeff : ZMod p)`;
3. Every `q ∈ S_irred` has `p`-integral coefficients (`hLoc q : ∀ k, IsLocalInt p (q.coeff k)`),
   and its reduction `(liftLocalIntPoly p hp q (hLoc q)).map (ratModPHom p hp)` factors in
   `(ZMod p)[X]` into a product of linear factors `(X - C ρ)` over a list `rootsP q : List (ZMod p)`
   of length `q.natDegree` with `(rootsP q).Nodup`, pairwise disjoint across distinct `q1 ≠ q2` in
   `S_irred`, such that every difference `ρ1 - ρ2` between distinct roots across `S_irred` is a
   nonzero square in `ZMod p`. -/
theorem exists_completely_split_prime_for_finset
    (ℱ : Finset (Polynomial ℤ)) (hℱ : ∀ f ∈ ℱ, f ≠ 0) (N0 : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime),
      p ≠ 2 ∧ N0 < p ∧ p % 4 = 1 ∧ IsSquare (-1 : ZMod p) ∧
      (∀ f ∈ ℱ, ¬ ((p : ℤ) ∣ f.leadingCoeff) ∧ IsSquare (f.leadingCoeff : ZMod p)) ∧
      ∃ (S_irred : Finset (Polynomial ℚ))
        (hLoc : ∀ q ∈ S_irred, ∀ k : ℕ, IsLocalInt p (q.coeff k))
        (rootsP : ∀ q ∈ S_irred, List (ZMod p)),
        (∀ f ∈ ℱ, ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ)),
          q ∈ S_irred) ∧
        (∀ q (hq : q ∈ S_irred),
          q.Monic ∧ 1 ≤ q.natDegree ∧
          (rootsP q hq).length = q.natDegree ∧ (rootsP q hq).Nodup ∧
          (liftLocalIntPoly p hp q (hLoc q hq)).map (ratModPHom p hp) =
            ((rootsP q hq).map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod) ∧
        (∀ q1 (hq1 : q1 ∈ S_irred) q2 (hq2 : q2 ∈ S_irred),
          ∀ ρ1 ∈ rootsP q1 hq1, ∀ ρ2 ∈ rootsP q2 hq2,
            (q1 ≠ q2 → ρ1 ≠ ρ2) ∧ (ρ1 ≠ ρ2 → IsSquare (ρ1 - ρ2))) := by
  classical
  obtain ⟨S_irred, μ, Wi, Hi, Wγ, Hγ, rootPolys, HQ, Wδ, Hδ, Winv, Hinv,
      hS_mem, hS_spec, hS_disj, hμ_deg_ge2, hμ_c0_ne, hHi, hHγ, hHQ, hPair⟩ :=
    exists_galois_polynomial_witnesses_for_finset ℱ hℱ
  let allRootPolys : Finset (Polynomial ℚ) :=
    S_irred.biUnion (fun q => (rootPolys q).toFinset)
  let Q_lift (q : Polynomial ℚ) : Polynomial (Polynomial ℚ) :=
    ((rootPolys q).map (fun W => Polynomial.X - Polynomial.C W)).prod -
      q.map (Polynomial.C : ℚ →+* Polynomial ℚ)
  let pairPolys : Finset (Polynomial ℚ × Polynomial ℚ) :=
    allRootPolys.biUnion (fun W1 => (allRootPolys.erase W1).image (fun W2 => (W1, W2)))
  let S_base : Finset (Polynomial ℚ) := {μ, Wi, Hi} ∪ S_irred ∪ allRootPolys
  let S_lead : Finset (Polynomial ℚ) := ℱ.image Wγ ∪ ℱ.image Hγ
  let S_pair : Finset (Polynomial ℚ) :=
    pairPolys.image (fun pr => Wδ pr.1 pr.2) ∪
    pairPolys.image (fun pr => Hδ pr.1 pr.2) ∪
    pairPolys.image (fun pr => Winv pr.1 pr.2) ∪
    pairPolys.image (fun pr => Hinv pr.1 pr.2)
  let S_Q : Finset (Polynomial ℚ) :=
    S_irred.biUnion (fun q =>
      (Finset.range ((Q_lift q).natDegree + 1)).image (fun m => HQ q m))
  let allQPolys : Finset (Polynomial ℚ) := S_base ∪ S_lead ∪ S_pair ∪ S_Q
  let M_den : ℕ := ∏ P ∈ allQPolys, polyDenProd P
  let M_lead : ℕ := ∏ f ∈ ℱ, (f.leadingCoeff).natAbs
  let M_bad : ℕ := M_den * M_lead
  have hM_den_pos : 0 < M_den := Finset.prod_pos (fun P _ => polyDenProd_pos P)
  have hM_lead_pos : 0 < M_lead := Finset.prod_pos (fun f hf =>
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hℱ f hf)))
  have hM_bad_pos : 0 < M_bad := Nat.mul_pos hM_den_pos hM_lead_pos
  let gμ : Polynomial ℤ := clearDenPoly μ
  have hgμ_map : gμ.map (Int.castRingHom ℚ) = Polynomial.C (polyDenProd μ : ℚ) * μ :=
    clearDenPoly_map_rat μ
  have hdenμ_q_ne : (polyDenProd μ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (polyDenProd_pos μ))
  have hgμ_deg_ge2 : 2 ≤ gμ.natDegree := by
    have hle : (gμ.map (Int.castRingHom ℚ)).natDegree ≤ gμ.natDegree :=
      Polynomial.natDegree_map_le
    rw [hgμ_map, Polynomial.natDegree_C_mul hdenμ_q_ne] at hle
    omega
  have hgμ_c0 : gμ.coeff 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P : Polynomial ℚ => P.coeff 0) hgμ_map
    simp only [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at h1
    exact hμ_c0_ne ((mul_eq_zero.mp h1.symm).resolve_left hdenμ_q_ne)
  obtain ⟨p, t0, hp, hp_ne2, hp_gt, hp_not_M, ht0_root⟩ :=
    exists_prime_root_of_nonconstant_int_poly gμ hgμ_deg_ge2 hgμ_c0 M_bad hM_bad_pos N0
  have : Fact p.Prime := ⟨hp⟩
  have hp_not_Mden : ¬ (p ∣ M_den) :=
    fun hd => hp_not_M (dvd_mul_of_dvd_left hd M_lead)
  have hp_not_Mlead : ¬ (p ∣ M_lead) :=
    fun hd => hp_not_M (dvd_mul_of_dvd_right hd M_den)
  have hLoc_of_mem : ∀ {P : Polynomial ℚ}, P ∈ allQPolys → ∀ k : ℕ, IsLocalInt p (P.coeff k) :=
    fun hP k => coeff_isLocalInt_of_not_dvd_polyDenProd hp _
      (not_dvd_polyDenProd_of_mem hp_not_Mden hP) k
  have hmem_base : ∀ {P : Polynomial ℚ}, P ∈ S_base → P ∈ allQPolys :=
    fun h => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))
  have hmem_lead : ∀ {P : Polynomial ℚ}, P ∈ S_lead → P ∈ allQPolys :=
    fun h => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))))
  have hmem_pair : ∀ {P : Polynomial ℚ}, P ∈ S_pair → P ∈ allQPolys :=
    fun h => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  have hmem_SQ : ∀ {P : Polynomial ℚ}, P ∈ S_Q → P ∈ allQPolys :=
    fun h => Finset.mem_union.mpr (Or.inr h)
  have hμ_mem : μ ∈ allQPolys := hmem_base (by simp [S_base])
  have hWi_mem : Wi ∈ allQPolys := hmem_base (by simp [S_base])
  have hHi_mem : Hi ∈ allQPolys := hmem_base (by simp [S_base])
  -- Prove `evalRatPolyModP p t0 μ = 0`:
  have hμ_loc := hLoc_of_mem hμ_mem
  have heval_μ_zero : evalRatPolyModP p t0 μ = 0 := by
    rw [evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc]
    have hRp_eq :
        gμ.map (Int.castRingHom (localIntSubring p hp)) =
          Polynomial.C (polyDenProd μ : localIntSubring p hp) *
            liftLocalIntPoly p hp μ hμ_loc := by
      apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
      rw [Polynomial.map_mul, Polynomial.map_C, liftLocalIntPoly_map_subtype p hp μ hμ_loc,
        Polynomial.map_map]
      have hcomp : (localIntSubring p hp).subtype.comp
          (Int.castRingHom (localIntSubring p hp)) = Int.castRingHom ℚ := by
        ext n; simp
      rw [hcomp, hgμ_map]
      simp
    have hev_gμ :
        Polynomial.eval₂ (ratModPHom p hp) t0
          (gμ.map (Int.castRingHom (localIntSubring p hp))) = 0 := by
      rw [Polynomial.eval₂_map]
      have hcomp : (ratModPHom p hp).comp (Int.castRingHom (localIntSubring p hp)) =
          Int.castRingHom (ZMod p) := by
        ext n; simp
      rw [hcomp]
      exact ht0_root
    rw [hRp_eq, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast] at hev_gμ
    have hden_ne0 : ((polyDenProd μ : ℕ) : ZMod p) ≠ 0 := fun h0 =>
      not_dvd_polyDenProd_of_mem hp_not_Mden hμ_mem
        ((ZMod.natCast_eq_zero_iff (polyDenProd μ) p).mp h0)
    exact (mul_eq_zero.mp hev_gμ).resolve_left hden_ne0
  -- 1. `IsSquare (-1 : ZMod p)` and `p % 4 = 1`:
  have hi_p_sq : (evalRatPolyModP p t0 Wi) ^ 2 = -1 := by
    have hWi_loc := hLoc_of_mem hWi_mem
    have hHi_loc := hLoc_of_mem hHi_mem
    have hRp :
        (liftLocalIntPoly p hp Wi hWi_loc) ^ 2 + 1 =
          liftLocalIntPoly p hp μ hμ_loc * liftLocalIntPoly p hp Hi hHi_loc := by
      apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_mul,
        liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype]
      exact hHi
    have hev := congrArg (Polynomial.eval₂ (ratModPHom p hp) t0) hRp
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, ← evalRatPolyModP_eq_eval₂_lift hp t0 Wi hWi_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc, heval_μ_zero, zero_mul] at hev
    exact eq_neg_of_add_eq_zero_left hev
  have hsq_neg1 : IsSquare (-1 : ZMod p) :=
    ⟨evalRatPolyModP p t0 Wi, by rw [← sq, hi_p_sq]⟩
  have hp_mod4 : p % 4 = 1 := by
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq_neg1
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    omega
  -- 2. Leading coefficients of `f ∈ ℱ`:
  have hlead_p : ∀ f ∈ ℱ, ¬ ((p : ℤ) ∣ f.leadingCoeff) ∧ IsSquare (f.leadingCoeff : ZMod p) := by
    intro f hf
    have hnd : ¬ ((p : ℤ) ∣ f.leadingCoeff) := by
      intro hd
      apply hp_not_Mlead
      have hd_abs : p ∣ (f.leadingCoeff).natAbs := Int.ofNat_dvd_left.mp hd
      exact dvd_trans hd_abs (Finset.dvd_prod_of_mem (fun g => (g.leadingCoeff).natAbs) hf)
    have hWγ_loc := hLoc_of_mem (hmem_lead (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem Wγ hf))))
    have hHγ_loc := hLoc_of_mem (hmem_lead (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem Hγ hf))))
    have hRp :
        (liftLocalIntPoly p hp (Wγ f) hWγ_loc) ^ 2 -
          Polynomial.C (f.leadingCoeff : localIntSubring p hp) =
          liftLocalIntPoly p hp μ hμ_loc * liftLocalIntPoly p hp (Hγ f) hHγ_loc := by
      apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_mul,
        liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype,
        map_intCast]
      exact hHγ f hf
    have hev := congrArg (Polynomial.eval₂ (ratModPHom p hp) t0) hRp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_intCast,
      Polynomial.eval₂_mul, ← evalRatPolyModP_eq_eval₂_lift hp t0 (Wγ f) hWγ_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc, heval_μ_zero, zero_mul] at hev
    exact ⟨hnd, ⟨evalRatPolyModP p t0 (Wγ f), by rw [← sq, sub_eq_zero.mp hev]⟩⟩
  -- 3. Root reductions and pairwise differences:
  have hS_loc : ∀ q ∈ S_irred, ∀ k : ℕ, IsLocalInt p (q.coeff k) :=
    fun q hq => hLoc_of_mem (hmem_base (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq)))))
  have hroot_in_all : ∀ q ∈ S_irred, ∀ W ∈ rootPolys q, W ∈ allRootPolys :=
    fun q hq W hW => Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr hW⟩
  have hW_loc : ∀ {W : Polynomial ℚ}, W ∈ allRootPolys → ∀ k : ℕ, IsLocalInt p (W.coeff k) :=
    fun hW => hLoc_of_mem (hmem_base (Finset.mem_union.mpr (Or.inr hW)))
  have hdiff_mod : ∀ q1 ∈ S_irred, ∀ q2 ∈ S_irred,
      ∀ W1 ∈ rootPolys q1, ∀ W2 ∈ rootPolys q2, W1 ≠ W2 →
        evalRatPolyModP p t0 W1 ≠ evalRatPolyModP p t0 W2 ∧
        IsSquare (evalRatPolyModP p t0 W1 - evalRatPolyModP p t0 W2) := by
    intro q1 hq1 q2 hq2 W1 hW1 W2 hW2 hneW
    have hW1_all := hroot_in_all q1 hq1 W1 hW1
    have hW2_all := hroot_in_all q2 hq2 W2 hW2
    have hW2_er : W2 ∈ allRootPolys.erase W1 := Finset.mem_erase.mpr ⟨hneW.symm, hW2_all⟩
    have hpr : (W1, W2) ∈ pairPolys :=
      Finset.mem_biUnion.mpr ⟨W1, hW1_all, Finset.mem_image_of_mem _ hW2_er⟩
    have hWδ_loc := hLoc_of_mem (hmem_pair (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem (fun pr => Wδ pr.1 pr.2) hpr))))))))
    have hHδ_loc := hLoc_of_mem (hmem_pair (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem (fun pr => Hδ pr.1 pr.2) hpr))))))))
    have hWinv_loc := hLoc_of_mem (hmem_pair (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image_of_mem (fun pr => Winv pr.1 pr.2) hpr))))))
    have hHinv_loc := hLoc_of_mem (hmem_pair (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image_of_mem (fun pr => Hinv pr.1 pr.2) hpr))))
    have hW1_loc := hW_loc hW1_all
    have hW2_loc := hW_loc hW2_all
    obtain ⟨hEq_δ, hEq_inv⟩ := hPair q1 hq1 q2 hq2 W1 hW1 W2 hW2 hneW
    have hRp_δ :
        (liftLocalIntPoly p hp (Wδ W1 W2) hWδ_loc) ^ 2 -
          (liftLocalIntPoly p hp W1 hW1_loc - liftLocalIntPoly p hp W2 hW2_loc) =
          liftLocalIntPoly p hp μ hμ_loc * liftLocalIntPoly p hp (Hδ W1 W2) hHδ_loc := by
      apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul,
        liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype,
        liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype]
      exact hEq_δ
    have hev_δ := congrArg (Polynomial.eval₂ (ratModPHom p hp) t0) hRp_δ
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 (Wδ W1 W2) hWδ_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 W1 hW1_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 W2 hW2_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc, heval_μ_zero, zero_mul] at hev_δ
    have hsq_diff : IsSquare (evalRatPolyModP p t0 W1 - evalRatPolyModP p t0 W2) :=
      ⟨evalRatPolyModP p t0 (Wδ W1 W2), by rw [← sq, sub_eq_zero.mp hev_δ]⟩
    have hRp_inv :
        liftLocalIntPoly p hp (Winv W1 W2) hWinv_loc *
          (liftLocalIntPoly p hp W1 hW1_loc - liftLocalIntPoly p hp W2 hW2_loc) - 1 =
          liftLocalIntPoly p hp μ hμ_loc * liftLocalIntPoly p hp (Hinv W1 W2) hHinv_loc := by
      apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_mul, liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype,
        liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype, liftLocalIntPoly_map_subtype]
      exact hEq_inv
    have hev_inv := congrArg (Polynomial.eval₂ (ratModPHom p hp) t0) hRp_inv
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, ← evalRatPolyModP_eq_eval₂_lift hp t0 W1 hW1_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 W2 hW2_loc,
      ← evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc, heval_μ_zero, zero_mul] at hev_inv
    have hne_ev : evalRatPolyModP p t0 W1 ≠ evalRatPolyModP p t0 W2 := by
      intro heq
      rw [heq, sub_self, mul_zero] at hev_inv
      norm_num at hev_inv
    exact ⟨hne_ev, hsq_diff⟩
  let rootsP (q : Polynomial ℚ) (_hq : q ∈ S_irred) : List (ZMod p) :=
    (rootPolys q).map (evalRatPolyModP p t0)
  refine ⟨p, hp, hp_ne2, hp_gt, hp_mod4, hsq_neg1, hlead_p, S_irred, hS_loc, rootsP,
    hS_mem, ?_, ?_⟩
  · intro q hq
    obtain ⟨hmon, hdeg1, hlen, hnodup⟩ := hS_spec q hq
    have hlenP : (rootsP q hq).length = q.natDegree := by
      dsimp [rootsP]; rw [List.length_map, hlen]
    have hnodupP : (rootsP q hq).Nodup := by
      dsimp [rootsP]
      refine (List.nodup_map_iff_inj_on hnodup).mpr ?_
      intro W1 hW1 W2 hW2 heq
      by_contra hneW
      exact (hdiff_mod q hq q hq W1 hW1 W2 hW2 hneW).1 heq
    -- Factorization of `(liftLocalIntPoly p hp q (hS_loc q hq)).map (ratModPHom p hp)` in `(ZMod p)[X]`:
    let ev_p : Polynomial (localIntSubring p hp) →+* ZMod p :=
      Polynomial.eval₂RingHom (ratModPHom p hp) t0
    let Q_Rp : Polynomial (Polynomial (localIntSubring p hp)) :=
      ((rootPolys q).attach.map (fun ⟨W, hW⟩ =>
        Polynomial.X - Polynomial.C
          (liftLocalIntPoly p hp W (hW_loc (hroot_in_all q hq W hW))))).prod -
        (liftLocalIntPoly p hp q (hS_loc q hq)).map
          (Polynomial.C : localIntSubring p hp →+* Polynomial (localIntSubring p hp))
    have hQ_Rp_map :
        Q_Rp.map (Polynomial.mapRingHom (localIntSubring p hp).subtype) = Q_lift q := by
      dsimp [Q_Rp, Q_lift]
      rw [Polynomial.map_sub, Polynomial.map_list_prod, List.map_map]
      congr 1
      · conv_rhs => rw [← List.attach_map_subtype_val (rootPolys q), List.map_map]
        refine congrArg List.prod (List.map_congr_left (fun x _ => ?_))
        rcases x with ⟨W, hW⟩
        simp [Function.comp, liftLocalIntPoly_map_subtype]
      · rw [Polynomial.map_map]
        have hcomp1 :
            (Polynomial.mapRingHom (localIntSubring p hp).subtype).comp
              (Polynomial.C : localIntSubring p hp →+* Polynomial (localIntSubring p hp)) =
            (Polynomial.C : ℚ →+* Polynomial ℚ).comp (localIntSubring p hp).subtype := by
          ext x; simp
        rw [hcomp1, ← Polynomial.map_map, liftLocalIntPoly_map_subtype]
    have hQ_ev_zero : Q_Rp.map ev_p = 0 := by
      ext m
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hm_le : m ≤ (Q_lift q).natDegree
      · have hHQ_mem : HQ q m ∈ S_Q :=
          Finset.mem_biUnion.mpr ⟨q, hq,
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
        have hHQ_loc := hLoc_of_mem (hmem_SQ hHQ_mem)
        have hcoeff_Rp :
            Q_Rp.coeff m =
              liftLocalIntPoly p hp μ hμ_loc * liftLocalIntPoly p hp (HQ q m) hHQ_loc := by
          apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
          have hcm : (Q_Rp.coeff m).map (localIntSubring p hp).subtype = (Q_lift q).coeff m := by
            rw [← hQ_Rp_map, Polynomial.coeff_map]; rfl
          rw [hcm, Polynomial.map_mul, liftLocalIntPoly_map_subtype,
            liftLocalIntPoly_map_subtype]
          exact hHQ q hq m
        rw [hcoeff_Rp, map_mul]
        have hμ_ev0 : ev_p (liftLocalIntPoly p hp μ hμ_loc) = 0 := by
          change Polynomial.eval₂ (ratModPHom p hp) t0 (liftLocalIntPoly p hp μ hμ_loc) = 0
          rw [← evalRatPolyModP_eq_eval₂_lift hp t0 μ hμ_loc]
          exact heval_μ_zero
        rw [hμ_ev0, zero_mul]
      · have h0_Q : (Q_lift q).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcoeff_0 : Q_Rp.coeff m = 0 := by
          apply Polynomial.map_injective (localIntSubring p hp).subtype Subtype.val_injective
          have hcm : (Q_Rp.coeff m).map (localIntSubring p hp).subtype = (Q_lift q).coeff m := by
            rw [← hQ_Rp_map, Polynomial.coeff_map]; rfl
          rw [hcm, h0_Q, Polynomial.map_zero]
        rw [hcoeff_0, map_zero]
    have hfactP :
        (liftLocalIntPoly p hp q (hS_loc q hq)).map (ratModPHom p hp) =
          ((rootsP q hq).map (fun ρ => Polynomial.X - Polynomial.C ρ)).prod := by
      dsimp [Q_Rp] at hQ_ev_zero
      rw [Polynomial.map_sub, sub_eq_zero] at hQ_ev_zero
      have hrhs :
          ((liftLocalIntPoly p hp q (hS_loc q hq)).map
              (Polynomial.C : localIntSubring p hp →+* Polynomial (localIntSubring p hp))).map ev_p =
            (liftLocalIntPoly p hp q (hS_loc q hq)).map (ratModPHom p hp) := by
        rw [Polynomial.map_map]
        congr 1
        ext x
        dsimp [ev_p]
        simp
      rw [← hrhs, ← hQ_ev_zero, Polynomial.map_list_prod, List.map_map]
      dsimp [rootsP]
      conv_rhs => rw [← List.attach_map_subtype_val (rootPolys q), List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left (fun ⟨W, hW⟩ _ => ?_))
      dsimp [Function.comp]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change Polynomial.eval₂ (ratModPHom p hp) t0 _ = _
      rw [← evalRatPolyModP_eq_eval₂_lift hp t0 W (hW_loc (hroot_in_all q hq W hW))]
    exact ⟨hmon, hdeg1, hlenP, hnodupP, hfactP⟩
  · intro q1 hq1 q2 hq2 ρ1 hρ1 ρ2 hρ2
    dsimp [rootsP] at hρ1 hρ2
    rcases List.mem_map.mp hρ1 with ⟨W1, hW1, rfl⟩
    rcases List.mem_map.mp hρ2 with ⟨W2, hW2, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hne_q
      have hneW : W1 ≠ W2 := fun heq => hS_disj q1 hq1 q2 hq2 hne_q W1 hW1 (heq ▸ hW2)
      exact (hdiff_mod q1 hq1 q2 hq2 W1 hW1 W2 hW2 hneW).1
    · intro hne_ρ
      have hneW : W1 ≠ W2 := fun heq => hne_ρ (by rw [heq])
      exact (hdiff_mod q1 hq1 q2 hq2 W1 hW1 W2 hW2 hneW).2

/-! ### Pointwise Rational Evaluation and Main Univariate `3`-Unknown Obstruction Theorems -/

private def IsLocalUnit (p : ℕ) (x : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ x = (u : ℚ) / (v : ℚ)

private lemma isLocalUnit_one {p : ℕ} (hp : p.Prime) : IsLocalUnit p 1 :=
  ⟨1, 1, fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd),
    fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), by simp⟩

private lemma isLocalUnit_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalUnit p x) (hy : IsLocalUnit p y) : IsLocalUnit p (x * y) := by
  rcases hx with ⟨ux, vx, hnux, hnvx, rfl⟩
  rcases hy with ⟨uy, vy, hnuy, hnvy, rfl⟩
  exact ⟨ux * uy, vx * vy,
    fun hd => (int_prime_dvd_mul hp hd).elim hnux hnuy,
    fun hd => (int_prime_dvd_mul hp hd).elim hnvx hnvy,
    by push_cast; ring⟩

private lemma isLocalUnit_div {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalUnit p x) (hy : IsLocalUnit p y) : IsLocalUnit p (x / y) := by
  rcases hx with ⟨ux, vx, hnux, hnvx, rfl⟩
  rcases hy with ⟨uy, vy, hnuy, hnvy, rfl⟩
  refine ⟨ux * vy, vx * uy,
    fun hd => (int_prime_dvd_mul hp hd).elim hnux hnvy,
    fun hd => (int_prime_dvd_mul hp hd).elim hnvx hnuy, ?_⟩
  push_cast; simp [div_eq_mul_inv]; ring

private lemma isLocalUnit_multiset_prod {p : ℕ} (hp : p.Prime) (M : Multiset ℚ)
    (hM : ∀ x ∈ M, IsLocalUnit p x) : IsLocalUnit p M.prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using isLocalUnit_one hp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact isLocalUnit_mul hp (hM a (Multiset.mem_cons_self a s))
      (ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx)))

private lemma list_prod_ne_zero_of_forall {F : Type*} [Field F] (L : List F)
    (hL : ∀ x ∈ L, x ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => rw [List.prod_nil]; exact one_ne_zero
  | cons a s ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL a (by simp)) (ih (fun x hx => hL x (by simp [hx])))

private lemma list_prod_ne_zero_and_isSquare {F : Type*} [Field F] (L : List F)
    (hL : ∀ x ∈ L, x ≠ 0 ∧ IsSquare x) : L.prod ≠ 0 ∧ IsSquare L.prod := by
  induction L with
  | nil => rw [List.prod_nil]; exact ⟨one_ne_zero, ⟨1, by ring⟩⟩
  | cons a s ih =>
    rw [List.prod_cons]
    obtain ⟨ha_ne, ha_sq⟩ := hL a (by simp)
    obtain ⟨hs_ne, hs_sq⟩ := ih (fun x hx => hL x (by simp [hx]))
    exact ⟨mul_ne_zero ha_ne hs_ne, ha_sq.mul hs_sq⟩

private lemma inSingleGenGroup_pow {p : ℕ} (hp : p.Prime) {Q : ℚ} (hQ : Q ≠ 0) (n : ℕ) :
    InSingleGenGroup p Q (Q ^ n) := by
  induction n with
  | zero => simpa using inSingleGenGroup_of_sqClass (inLocalSquareClass_one hp)
  | succ k ih =>
    rw [pow_succ]
    exact inSingleGenGroup_mul hp hQ ih (inSingleGenGroup_self hp Q)

/-- **Univariate `3`-Unknown (`m = 3`) Quaternion/Châtelet Reciprocity Obstruction**:
For every finite family of pairs of rational functions `{(AN i / AD i, BN i / BD i)}_{i : Fin r}`
(`AN i, AD i, BN i, BD i ∈ ℤ[T]`, all nonzero polynomials of arbitrary degrees), every finite
exceptional prime set `S_exc : Finset ℕ`, and every threshold `N0 : ℕ`, there exists an odd prime
`p > N0` with `p ∉ S_exc` and `p % 4 = 1` such that for **every** branch `i : Fin r` and **every**
`T ∈ ℚ` at which `AN i, AD i, BN i, BD i` do not vanish:
`¬ IsLocallyRamifiedOdd p (aeval T (AN i) / aeval T (AD i)) (aeval T (BN i) / aeval T (BD i))`. -/
theorem no_3_unknown_univariate_quaternion_reciprocity
    {r : ℕ} (AN AD BN BD : Fin r → Polynomial ℤ)
    (hAN : ∀ i, AN i ≠ 0) (hAD : ∀ i, AD i ≠ 0)
    (hBN : ∀ i, BN i ≠ 0) (hBD : ∀ i, BD i ≠ 0)
    (S_exc : Finset ℕ) (N0 : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p ∉ S_exc ∧ p % 4 = 1 ∧
      ∀ (i : Fin r) (T : ℚ),
        Polynomial.aeval T (AN i) ≠ 0 → Polynomial.aeval T (AD i) ≠ 0 →
        Polynomial.aeval T (BN i) ≠ 0 → Polynomial.aeval T (BD i) ≠ 0 →
        ¬ IsLocallyRamifiedOdd p
          (Polynomial.aeval T (AN i) / Polynomial.aeval T (AD i))
          (Polynomial.aeval T (BN i) / Polynomial.aeval T (BD i)) := by
  classical
  let ℱ : Finset (Polynomial ℤ) :=
    Finset.univ.image AN ∪ Finset.univ.image AD ∪ Finset.univ.image BN ∪ Finset.univ.image BD
  have hℱ : ∀ f ∈ ℱ, f ≠ 0 := by
    intro f hf
    simp only [ℱ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hAN i
    · exact hAD i
    · exact hBN i
    · exact hBD i
  let N_bound : ℕ := max N0 (S_exc.sup id)
  obtain ⟨p, hp, hp_ne2, hp_gt, hp_mod4, hsq_neg1, hlead_p,
      S_irred, hLoc, rootsP, hS_mem, hS_fact, hS_diff⟩ :=
    exists_completely_split_prime_for_finset ℱ hℱ N_bound
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt_N0 : N0 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_not_exc : p ∉ S_exc := by
    intro hmem
    have hle : p ≤ S_exc.sup id := Finset.le_sup (f := id) hmem
    have hlt : S_exc.sup id < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    omega
  refine ⟨p, hp, hp_ne2, hp_gt_N0, hp_not_exc, hp_mod4, ?_⟩
  intro i T hAN_T hAD_T hBN_T hBD_T
  have hmem_AN : AN i ∈ ℱ := by
    simp only [ℱ, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem AN (Finset.mem_univ i))))
  have hmem_AD : AD i ∈ ℱ := by
    simp only [ℱ, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem AD (Finset.mem_univ i))))
  have hmem_BN : BN i ∈ ℱ := by
    simp only [ℱ, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem BN (Finset.mem_univ i)))
  have hmem_BD : BD i ∈ ℱ := by
    simp only [ℱ, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem BD (Finset.mem_univ i))
  -- Helper evaluating any `f ∈ ℱ` via its `ℚ`-normalizedFactors:
  have hfactor_eval : ∀ f ∈ ℱ,
      Polynomial.aeval T f =
        (f.leadingCoeff : ℚ) *
          ((UniqueFactorizationMonoid.normalizedFactors
            (f.map (Int.castRingHom ℚ))).map (Polynomial.eval T)).prod := by
    intro f hf
    have hEq := (int_poly_eq_C_leadingCoeff_mul_normalizedFactors_prod f (hℱ f hf)).1
    have h1 : Polynomial.aeval T f = (f.map (Int.castRingHom ℚ)).eval T := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; rfl
    rw [h1]
    conv_lhs => rw [hEq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_multiset_prod]
  have hlead_sqClass : ∀ f ∈ ℱ, InLocalSquareClass p (f.leadingCoeff : ℚ) := by
    intro f hf
    obtain ⟨hnd, hsq⟩ := hlead_p f hf
    exact ⟨1, f.leadingCoeff, one_ne_zero, hnd, hsq, by simp⟩
  by_cases hT_int : IsLocalInt p T
  · -- `T ∈ ℤ_{(p)}`: reduce `T` modulo `p` to `tBar ∈ ZMod p`:
    let Rp := localIntSubring p hp
    let tRp : Rp := ⟨T, hT_int⟩
    let tBar : ZMod p := ratModPHom p hp tRp
    have hq_mod : ∀ q (hq : q ∈ S_irred),
        ∃ qRp : Rp, qRp.1 = q.eval T ∧
          ratModPHom p hp qRp = ((rootsP q hq).map (fun ρ => tBar - ρ)).prod := by
      intro q hq
      let qPolyRp : Polynomial Rp := liftLocalIntPoly p hp q (hLoc q hq)
      let qRp : Rp := qPolyRp.eval tRp
      have hval : qRp.1 = q.eval T := by
        change Rp.subtype (qPolyRp.eval tRp) = q.eval T
        have hmap_ev : Rp.subtype (qPolyRp.eval tRp) = (qPolyRp.map Rp.subtype).eval (Rp.subtype tRp) :=
          (Polynomial.hom_eval₂ qPolyRp (RingHom.id Rp) Rp.subtype tRp).trans
            (by rw [RingHom.comp_id, ← Polynomial.eval_map])
        rw [hmap_ev, liftLocalIntPoly_map_subtype]
        rfl
      have hmod : ratModPHom p hp qRp = ((rootsP q hq).map (fun ρ => tBar - ρ)).prod := by
        dsimp [qRp, tBar]
        have hmap_ev : ratModPHom p hp (qPolyRp.eval tRp) =
            (qPolyRp.map (ratModPHom p hp)).eval (ratModPHom p hp tRp) :=
          (Polynomial.hom_eval₂ qPolyRp (RingHom.id Rp) (ratModPHom p hp) tRp).trans
            (by rw [RingHom.comp_id, ← Polynomial.eval_map])
        rw [hmap_ev, (hS_fact q hq).2.2.2.2, eval_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left (fun ρ _ => ?_))
        simp [Function.comp]
      exact ⟨qRp, hval, hmod⟩
    by_cases hex_root : ∃ q0 : Polynomial ℚ, ∃ hq0 : q0 ∈ S_irred, tBar ∈ rootsP q0 hq0
    · -- Single active irreducible `q0 ∈ S_irred` modulo `p`:
      rcases hex_root with ⟨q0, hq0, htBar_mem⟩
      let Q : ℚ := if q0.eval T = 0 then 1 else q0.eval T
      have hQ_ne : Q ≠ 0 := by
        dsimp [Q]; split_ifs with h0
        · exact one_ne_zero
        · exact h0
      have hf_in_group : ∀ f ∈ ℱ, Polynomial.aeval T f ≠ 0 →
          InSingleGenGroup p Q (Polynomial.aeval T f) := by
        intro f hf hf_ne
        rw [hfactor_eval f hf]
        refine inSingleGenGroup_mul hp hQ_ne
          (inSingleGenGroup_of_sqClass (hlead_sqClass f hf)) ?_
        apply inSingleGenGroup_multiset_prod hp hQ_ne
        intro val hval
        rcases Multiset.mem_map.mp hval with ⟨q, hq_nf, rfl⟩
        have hq_S : q ∈ S_irred := hS_mem f hf q hq_nf
        by_cases hqq0 : q = q0
        · subst hqq0
          have hq_ne0 : q.eval T ≠ 0 := by
            intro h0
            apply hf_ne
            rw [hfactor_eval f hf]
            have hprod0 : ((UniqueFactorizationMonoid.normalizedFactors
                (f.map (Int.castRingHom ℚ))).map (Polynomial.eval T)).prod = 0 :=
              Multiset.prod_eq_zero (by rw [← h0]; exact Multiset.mem_map_of_mem _ hq_nf)
            rw [hprod0, mul_zero]
          have hQ_eq : Q = q.eval T := by
            dsimp [Q]; exact ite_eq_right_iff.mpr (fun h0 => absurd h0 hq_ne0)
          rw [← hQ_eq]
          exact inSingleGenGroup_self hp Q
        · obtain ⟨qRp, hqval, hqmod⟩ := hq_mod q hq_S
          have hprod_sq : ((rootsP q hq_S).map (fun ρ => tBar - ρ)).prod ≠ 0 ∧
              IsSquare (((rootsP q hq_S).map (fun ρ => tBar - ρ)).prod) := by
            apply list_prod_ne_zero_and_isSquare
            intro x hx
            rcases List.mem_map.mp hx with ⟨ρ, hρ, rfl⟩
            have hpair := hS_diff q0 hq0 q hq_S tBar htBar_mem ρ hρ
            have hne_ρ : tBar ≠ ρ := hpair.1 (Ne.symm hqq0)
            exact ⟨sub_ne_zero.mpr hne_ρ, hpair.2 hne_ρ⟩
          rw [← hqmod] at hprod_sq
          rw [← hqval]
          exact inSingleGenGroup_of_sqClass
            (inLocalSquareClass_of_ratModPHom_isSquare hp qRp hprod_sq.1 hprod_sq.2)
      exact not_isLocallyRamifiedOdd_of_single_generator hsq_neg1
        (inSingleGenGroup_div hp hQ_ne
          (hf_in_group (AN i) hmem_AN hAN_T) (hf_in_group (AD i) hmem_AD hAD_T))
        (inSingleGenGroup_div hp hQ_ne
          (hf_in_group (BN i) hmem_BN hBN_T) (hf_in_group (BD i) hmem_BD hBD_T))
    · -- No irreducible `q ∈ S_irred` vanishes at `tBar` mod `p`: both `A(T)` and `B(T)` are `p`-units!
      have hf_unit : ∀ f ∈ ℱ, IsLocalUnit p (Polynomial.aeval T f) := by
        intro f hf
        rw [hfactor_eval f hf]
        have hlead_u : IsLocalUnit p (f.leadingCoeff : ℚ) :=
          ⟨f.leadingCoeff, 1, (hlead_p f hf).1,
            fun hd => hp.not_dvd_one (Int.ofNat_dvd.mp hd), by simp⟩
        refine isLocalUnit_mul hp hlead_u (isLocalUnit_multiset_prod hp _ ?_)
        intro val hval
        rcases Multiset.mem_map.mp hval with ⟨q, hq_nf, rfl⟩
        have hq_S : q ∈ S_irred := hS_mem f hf q hq_nf
        obtain ⟨qRp, hqval, hqmod⟩ := hq_mod q hq_S
        have hne_mod : ratModPHom p hp qRp ≠ 0 := by
          rw [hqmod]
          have hall_ne : ∀ x ∈ (rootsP q hq_S).map (fun ρ => tBar - ρ), x ≠ 0 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨ρ, hρ, rfl⟩
            intro hsub
            exact hex_root ⟨q, hq_S, (sub_eq_zero.mp hsub) ▸ hρ⟩
          exact list_prod_ne_zero_of_forall _ hall_ne
        rw [← hqval]
        exact isLocalInt_unit_of_ratModPHom_ne_zero hp qRp hne_mod
      rcases isLocalUnit_div hp (hf_unit (AN i) hmem_AN) (hf_unit (AD i) hmem_AD) with
        ⟨uA, vA, hnuA, hnvA, hA_eq⟩
      rcases isLocalUnit_div hp (hf_unit (BN i) hmem_BN) (hf_unit (BD i) hmem_BD) with
        ⟨uB, vB, hnuB, hnvB, hB_eq⟩
      intro hram
      exact not_isLocallyRamifiedOdd_of_both_units_up_to_sq hram
        one_ne_zero one_ne_zero hnuA hnvA hnuB hnvB
        (by rw [hA_eq]; ring) (by rw [hB_eq]; ring)
  · -- `T ∉ ℤ_{(p)}` (`p ∣ T.den`): `1 / T ∈ ℤ_{(p)}` with residue `0` mod `p`, so `Q = T` is the single generator!
    have hT_ne : T ≠ 0 := fun h0 =>
      hT_int (h0 ▸ (localIntSubring p hp).zero_mem)
    have hp_den : p ∣ T.den := by
      by_contra hnd
      exact hT_int ((isLocalInt_iff_not_dvd_den hp T).mpr hnd)
    have hnuT : ¬ ((p : ℤ) ∣ T.num) := by
      intro hdu
      have hg : p ∣ Nat.gcd T.num.natAbs T.den :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdu) hp_den
      rw [T.reduced] at hg
      exact hp.not_dvd_one hg
    have huT_ne : T.num ≠ 0 := fun h0 => hnuT (h0 ▸ dvd_zero _)
    let invT : ℚ := 1 / T
    have hinvT_eq : invT = ((T.den : ℤ) : ℚ) / (T.num : ℚ) := by
      dsimp [invT]
      conv_lhs => rw [← Rat.num_div_den T]
      push_cast; rw [one_div_div]
    have hinvT_int : IsLocalInt p invT := ⟨(T.den : ℤ), T.num, hnuT, huT_ne, hinvT_eq⟩
    let Rp := localIntSubring p hp
    let invTRp : Rp := ⟨invT, hinvT_int⟩
    have hinvT_mod0 : ratModPHom p hp invTRp = 0 := by
      change ratModP p invT = 0
      rw [hinvT_eq, ratModP_div hp (T.den : ℤ) T.num hnuT]
      have hden0 : ((T.den : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (T.den : ℤ) p).mpr (Int.ofNat_dvd.mpr hp_den)
      rw [hden0, zero_mul]
    have hq_inf : ∀ q (hq : q ∈ S_irred), InSingleGenGroup p T (q.eval T) := by
      intro q hq
      obtain ⟨hmon, hdeg1, _, _, _⟩ := hS_fact q hq
      let d : ℕ := q.natDegree
      let uRp : Rp :=
        1 + ∑ k ∈ Finset.range d, ⟨q.coeff k, hLoc q hq k⟩ * invTRp ^ (d - k)
      have hu_eq : q.eval T = uRp.1 * T ^ d := by
        have huRp_val : uRp.1 = 1 + ∑ k ∈ Finset.range d, q.coeff k * invT ^ (d - k) := by
          change Rp.subtype uRp = _
          dsimp [uRp]
          simp [invTRp]
        rw [huRp_val, Polynomial.eval_eq_sum_range (p := q), Finset.sum_range_succ]
        have htop : q.coeff d = 1 := hmon.leadingCoeff
        rw [htop, one_mul, add_comm, add_mul, one_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hlt : k < d := Finset.mem_range.mp hk
        have hpow_id : invT ^ (d - k) * T ^ d = T ^ k := by
          have hd_split : d = (d - k) + k := by omega
          nth_rw 2 [hd_split]
          rw [pow_add, ← mul_assoc, ← mul_pow]
          have h1 : invT * T = 1 := one_div_mul_cancel hT_ne
          rw [h1, one_pow, one_mul]
        rw [mul_assoc, hpow_id]
      have hu_mod1 : ratModPHom p hp uRp = 1 := by
        dsimp [uRp]
        rw [map_add, map_one, map_sum]
        have hsum0 :
            (∑ k ∈ Finset.range d,
              ratModPHom p hp (⟨q.coeff k, hLoc q hq k⟩ * invTRp ^ (d - k))) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hpos_dk : d - k ≠ 0 := by
            have := Finset.mem_range.mp hk; omega
          rw [map_mul, map_pow, hinvT_mod0, zero_pow hpos_dk, mul_zero]
        rw [hsum0, add_zero]
      have hu_sq : InLocalSquareClass p uRp.1 :=
        inLocalSquareClass_of_ratModPHom_isSquare hp uRp
          (by rw [hu_mod1]; exact one_ne_zero) (by rw [hu_mod1]; exact ⟨1, by ring⟩)
      rw [hu_eq]
      exact inSingleGenGroup_mul hp hT_ne
        (inSingleGenGroup_of_sqClass hu_sq) (inSingleGenGroup_pow hp hT_ne d)
    have hf_inf : ∀ f ∈ ℱ, InSingleGenGroup p T (Polynomial.aeval T f) := by
      intro f hf
      rw [hfactor_eval f hf]
      refine inSingleGenGroup_mul hp hT_ne
        (inSingleGenGroup_of_sqClass (hlead_sqClass f hf)) ?_
      apply inSingleGenGroup_multiset_prod hp hT_ne
      intro val hval
      rcases Multiset.mem_map.mp hval with ⟨q, hq_nf, rfl⟩
      exact hq_inf q (hS_mem f hf q hq_nf)
    exact not_isLocallyRamifiedOdd_of_single_generator hsq_neg1
      (inSingleGenGroup_div hp hT_ne (hf_inf (AN i) hmem_AN) (hf_inf (AD i) hmem_AD))
      (inSingleGenGroup_div hp hT_ne (hf_inf (BN i) hmem_BN) (hf_inf (BD i) hmem_BD))

/-- **Rational-Curve Collapse Obstruction for Sun's `4`-Unknown Polynomial `sunPoly4`**:
No finite collection of rational-curve specializations `s = sN i(T) / sD i(T)`,
`t = tN i(T) / tD i(T)` (`i : Fin r`, `sD i ≠ 0`, `tD i ≠ 0` in `ℤ[T]`) can collapse Sun's
`4`-unknown polynomial `sunPoly4(x, s, t, y, z)` into a `3`-unknown Diophantine definition of
`ℚ \ ℤ`: for every threshold `N0 : ℕ`, there exists an odd prime `p > N0` (`p % 4 = 1`) such that
`1 / (p : ℚ) ∈ ℚ \ ℤ` while for every branch `i : Fin r` and every `(T, y, z) ∈ ℚ^3` (with
`sD i(T) ≠ 0` and `tD i(T) ≠ 0`), `sunPoly4(1/p, s_i(T), t_i(T), y, z) ≠ 0`. -/
theorem no_3_unknown_rational_curve_collapse_of_sunPoly4
    {r : ℕ} (sN sD tN tD : Fin r → Polynomial ℤ)
    (hsD : ∀ i, sD i ≠ 0) (htD : ∀ i, tD i ≠ 0) (N0 : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p % 4 = 1 ∧
      (1 / (p : ℚ)) ∉ Set.range (Int.cast : ℤ → ℚ) ∧
      ∀ (i : Fin r) (T y z : ℚ),
        Polynomial.aeval T (sD i) ≠ 0 → Polynomial.aeval T (tD i) ≠ 0 →
        MvPolynomial.aeval
          ![1 / (p : ℚ),
            Polynomial.aeval T (sN i) / Polynomial.aeval T (sD i),
            Polynomial.aeval T (tN i) / Polynomial.aeval T (tD i),
            y, z] sunPoly4 ≠ 0 := by
  classical
  -- Express `sunA (t_i(T))` and `2 * sunV (s_i(T)) (t_i(T))` as ratios of nonzero `ℤ[T]` polynomials:
  let DP (i : Fin r) : Polynomial ℤ := (tD i) ^ 2 + 2 * (tN i) ^ 2
  let NP (i : Fin r) : Polynomial ℤ := DP i + 2 * (tN i) * (tD i)
  let AN (i : Fin r) : Polynomial ℤ := (DP i) ^ 2 + 4 * (NP i) ^ 2
  let AD (i : Fin r) : Polynomial ℤ := (DP i) ^ 2
  let BN (i : Fin r) : Polynomial ℤ :=
    2 * ((sN i) * (tD i) ^ 2) ^ 2 -
      2 * ((sN i) * (tD i) ^ 2) * ((sD i) * (DP i)) -
      18 * ((sD i) * (NP i)) ^ 2
  let BD (i : Fin r) : Polynomial ℤ := ((sD i) * (DP i)) ^ 2
  -- Verify `AN i, AD i, BN i, BD i ≠ 0` by picking `T0 : ℚ` avoiding the finite root set of `sD i * tD i`:
  have hex_nonroot : ∀ i : Fin r, ∃ T0 : ℚ,
      Polynomial.aeval T0 (sD i) ≠ 0 ∧ Polynomial.aeval T0 (tD i) ≠ 0 := by
    intro i
    let sDQ : Polynomial ℚ := (sD i).map (Int.castRingHom ℚ)
    let tDQ : Polynomial ℚ := (tD i).map (Int.castRingHom ℚ)
    have hsDQ : sDQ ≠ 0 :=
      Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ)) |>.mpr (hsD i)
    have htDQ : tDQ ≠ 0 :=
      Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ)) |>.mpr (htD i)
    obtain ⟨T0, hT0⟩ := Infinite.exists_notMem_finset (sDQ.roots.toFinset ∪ tDQ.roots.toFinset)
    refine ⟨T0, ?_, ?_⟩
    · intro h0
      have hr : sDQ.eval T0 = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
      exact hT0 (by simp [(Polynomial.mem_roots hsDQ).mpr hr])
    · intro h0
      have hr : tDQ.eval T0 = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
      exact hT0 (by simp [(Polynomial.mem_roots htDQ).mpr hr])
  have hAB_eval : ∀ (i : Fin r) (T : ℚ),
      Polynomial.aeval T (sD i) ≠ 0 → Polynomial.aeval T (tD i) ≠ 0 →
      let sVal : ℚ := Polynomial.aeval T (sN i) / Polynomial.aeval T (sD i)
      let tVal : ℚ := Polynomial.aeval T (tN i) / Polynomial.aeval T (tD i)
      Polynomial.aeval T (AN i) ≠ 0 ∧ Polynomial.aeval T (AD i) ≠ 0 ∧
      Polynomial.aeval T (BN i) ≠ 0 ∧ Polynomial.aeval T (BD i) ≠ 0 ∧
      sunA tVal = Polynomial.aeval T (AN i) / Polynomial.aeval T (AD i) ∧
      2 * sunV sVal tVal = Polynomial.aeval T (BN i) / Polynomial.aeval T (BD i) := by
    intro i T hsDT htDT
    dsimp only
    let sVal : ℚ := Polynomial.aeval T (sN i) / Polynomial.aeval T (sD i)
    let tVal : ℚ := Polynomial.aeval T (tN i) / Polynomial.aeval T (tD i)
    have hDP_eval : Polynomial.aeval T (DP i) = (Polynomial.aeval T (tD i)) ^ 2 * sunD tVal := by
      dsimp [DP, tVal]; unfold sunD
      simp only [map_add, map_mul, map_pow, map_ofNat]
      field_simp [htDT]
    have hNP_eval : Polynomial.aeval T (NP i) =
        (Polynomial.aeval T (tD i)) ^ 2 * sunN tVal := by
      dsimp [NP]; unfold sunN
      simp only [map_add, map_mul, map_ofNat, hDP_eval]
      dsimp [tVal]
      field_simp [htDT]
    have hDP_ne : Polynomial.aeval T (DP i) ≠ 0 := by
      rw [hDP_eval]
      exact mul_ne_zero (pow_ne_zero 2 htDT) (sunD_ne_zero tVal)
    have hAD_eval : Polynomial.aeval T (AD i) = (Polynomial.aeval T (DP i)) ^ 2 := by
      dsimp [AD]; simp
    have hAD_ne : Polynomial.aeval T (AD i) ≠ 0 := by
      rw [hAD_eval]; exact pow_ne_zero 2 hDP_ne
    have hA_eq : sunA tVal = Polynomial.aeval T (AN i) / Polynomial.aeval T (AD i) := by
      dsimp [AN, AD]; unfold sunA sunLittleA
      simp only [map_add, map_mul, map_pow, map_ofNat, hDP_eval, hNP_eval]
      have hd_ne : sunD tVal ≠ 0 := sunD_ne_zero tVal
      field_simp [htDT, hd_ne]
    have hAN_ne : Polynomial.aeval T (AN i) ≠ 0 := by
      intro h0
      have hA0 : sunA tVal = 0 := by rw [hA_eq, h0, zero_div]
      exact (ne_of_gt (sunA_isDyadicFiveModEight tVal).1) hA0
    have hBD_eval : Polynomial.aeval T (BD i) =
        (Polynomial.aeval T (sD i) * Polynomial.aeval T (DP i)) ^ 2 := by
      dsimp [BD]; simp
    have hBD_ne : Polynomial.aeval T (BD i) ≠ 0 := by
      rw [hBD_eval]; exact pow_ne_zero 2 (mul_ne_zero hsDT hDP_ne)
    have hB_eq : 2 * sunV sVal tVal = Polynomial.aeval T (BN i) / Polynomial.aeval T (BD i) := by
      dsimp [BN, BD, sVal]; unfold sunV sunLittleA
      simp only [map_sub, map_mul, map_pow, map_ofNat, hDP_eval, hNP_eval]
      have hd_ne : sunD tVal ≠ 0 := sunD_ne_zero tVal
      field_simp [hsDT, htDT, hd_ne]
      ring
    have hBN_ne : Polynomial.aeval T (BN i) ≠ 0 := by
      intro h0
      have hB0 : 2 * sunV sVal tVal = 0 := by rw [hB_eq, h0, zero_div]
      exact mul_ne_zero two_ne_zero (sunV_ne_zero sVal tVal) hB0
    exact ⟨hAN_ne, hAD_ne, hBN_ne, hBD_ne, hA_eq, hB_eq⟩
  have hAN : ∀ i, AN i ≠ 0 := by
    intro i h0; obtain ⟨T0, hs0, ht0⟩ := hex_nonroot i
    have hne := (hAB_eval i T0 hs0 ht0).1
    rw [h0, map_zero] at hne; exact hne rfl
  have hAD : ∀ i, AD i ≠ 0 := by
    intro i h0; obtain ⟨T0, hs0, ht0⟩ := hex_nonroot i
    have hne := (hAB_eval i T0 hs0 ht0).2.1
    rw [h0, map_zero] at hne; exact hne rfl
  have hBN : ∀ i, BN i ≠ 0 := by
    intro i h0; obtain ⟨T0, hs0, ht0⟩ := hex_nonroot i
    have hne := (hAB_eval i T0 hs0 ht0).2.2.1
    rw [h0, map_zero] at hne; exact hne rfl
  have hBD : ∀ i, BD i ≠ 0 := by
    intro i h0; obtain ⟨T0, hs0, ht0⟩ := hex_nonroot i
    have hne := (hAB_eval i T0 hs0 ht0).2.2.2.1
    rw [h0, map_zero] at hne; exact hne rfl
  obtain ⟨p, hp, hp_ne2, hp_gt, _, hp_mod4, hno_ram⟩ :=
    no_3_unknown_univariate_quaternion_reciprocity AN AD BN BD hAN hAD hBN hBD ∅ N0
  have hp_not_int : (1 / (p : ℚ)) ∉ Set.range (Int.cast : ℤ → ℚ) := by
    rintro ⟨n, hn⟩
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    have hpos : (0 : ℚ) < (n : ℚ) := by rw [hn]; positivity
    have hlt1 : (n : ℚ) < 1 := by
      rw [hn]; exact div_lt_one (by linarith) |>.mpr hp_gt1
    have hpos_z : 0 < n := by exact_mod_cast hpos
    have hlt1_z : n < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨p, hp, hp_ne2, hp_gt, hp_mod4, hp_not_int, ?_⟩
  intro i T y z hsDT htDT
  obtain ⟨hAN_T, hAD_T, hBN_T, hBD_T, hA_eq, hB_eq⟩ := hAB_eval i T hsDT htDT
  let sVal : ℚ := Polynomial.aeval T (sN i) / Polynomial.aeval T (sD i)
  let tVal : ℚ := Polynomial.aeval T (tN i) / Polynomial.aeval T (tD i)
  have hnot_ram_p : ¬ IsLocallyRamifiedOdd p (sunA tVal) (2 * sunV sVal tVal) := by
    rw [hA_eq, hB_eq]
    exact hno_ram i T hAN_T hAD_T hBN_T hBD_T
  obtain ⟨w, hram_w⟩ :=
    exists_odd_ramified_prime_of_dyadic_five_and_even_val
      (sunA_isDyadicFiveModEight tVal) (sunV_hasEvenDyadicVal sVal tVal)
  have hw_ne_p : w ≠ p := fun hwp_eq => hnot_ram_p (hwp_eq ▸ hram_w)
  have hxp_int_w : IsLocalInt w (1 / (p : ℚ)) := by
    refine ⟨1, (p : ℤ), ?_, Int.natCast_ne_zero.mpr hp.ne_zero, by push_cast; rfl⟩
    intro hd
    have hnat : w ∣ p := Int.ofNat_dvd.mp hd
    exact hw_ne_p (((Nat.dvd_prime hp).mp hnat).resolve_left hram_w.1.ne_one)
  have hxp_int_2 : IsLocalInt 2 (1 / (p : ℚ)) := by
    refine ⟨1, (p : ℤ), ?_, Int.natCast_ne_zero.mpr hp.ne_zero, by push_cast; rfl⟩
    intro hd
    have hnat : 2 ∣ p := Int.ofNat_dvd.mp hd
    exact hp_ne2 (((Nat.dvd_prime hp).mp hnat).resolve_left (by decide)).symm
  rw [sunPoly4_aeval_rat]
  refine mul_ne_zero (sunCorePoly4_ne_zero_of_ramified_odd hram_w hxp_int_w) ?_
  rw [sunDyadicPoly4_aeval_rat]
  intro hdyad
  have h3sq : sVal ^ 2 + tVal ^ 2 + y ^ 2 = 7 + 8 * (1 / (p : ℚ)) ^ 2 := by linarith
  exact ((dyadic_three_squares_iff (1 / (p : ℚ))).mpr ⟨sVal, tVal, y, h3sq⟩) hxp_int_2

/-! ## Section 4: Characteristic-`0` Obstruction Against Sun's Section 3 Input-Dependent Mechanism -/

/-- Evaluation of any nonzero integer polynomial `P ∈ ℤ[x]` at the fourth-power rational pole
`x = 1 / p^4` lies in `InLocalSquareClass p` whenever `p` does not divide `P.leadingCoeff` and
`P.leadingCoeff` is a quadratic residue modulo `p`. -/
private lemma inLocalSquareClass_aeval_inv_fourth_pow {p : ℕ} (hp : p.Prime)
    (P : Polynomial ℤ) (hnd : ¬ ((p : ℤ) ∣ P.leadingCoeff))
    (hsq : IsSquare (P.leadingCoeff : ZMod p)) :
    InLocalSquareClass p (Polynomial.aeval (1 / (p : ℚ) ^ 4) P) ∧
      Polynomial.aeval (1 / (p : ℚ) ^ 4) P ≠ 0 := by
  let m : ℕ := P.natDegree
  let NP : ℤ := ∑ k ∈ Finset.range (m + 1), P.coeff k * ((p : ℤ) ^ 4) ^ (m - k)
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hEq : Polynomial.aeval (1 / (p : ℚ) ^ 4) P =
      (1 / (p : ℚ) ^ (2 * m)) ^ 2 * (NP : ℚ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    dsimp [NP, m]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hle : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_r : (1 / (p : ℚ) ^ (2 * P.natDegree)) ^ 2 = (1 / (p : ℚ) ^ 4) ^ P.natDegree := by
      rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul]
      congr 2; omega
    have hcancel : (1 / (p : ℚ) ^ 4) ^ P.natDegree * ((p : ℚ) ^ 4) ^ (P.natDegree - k) =
        (1 / (p : ℚ) ^ 4) ^ k := by
      have hsplit : P.natDegree = k + (P.natDegree - k) := (Nat.add_sub_of_le hle).symm
      nth_rw 1 [hsplit]
      rw [pow_add, mul_assoc, ← mul_pow]
      have h1 : (1 / (p : ℚ) ^ 4) * (p : ℚ) ^ 4 = 1 :=
        one_div_mul_cancel (pow_ne_zero 4 hp_q_ne)
      rw [h1, one_pow, mul_one]
    rw [hpow_r]
    calc (P.coeff k : ℚ) * (1 / (p : ℚ) ^ 4) ^ k
        = (P.coeff k : ℚ) *
            ((1 / (p : ℚ) ^ 4) ^ P.natDegree * ((p : ℚ) ^ 4) ^ (P.natDegree - k)) := by
          rw [hcancel]
      _ = (1 / (p : ℚ) ^ 4) ^ P.natDegree *
            ((P.coeff k : ℚ) * ((p : ℚ) ^ 4) ^ (P.natDegree - k)) := by ring
  have hNP_mod : (NP : ZMod p) = (P.leadingCoeff : ZMod p) := by
    dsimp [NP]
    rw [Finset.sum_range_succ]
    push_cast
    have hsum0 :
        (∑ k ∈ Finset.range m,
          (P.coeff k : ZMod p) * (((p : ZMod p) ^ 4) ^ (m - k))) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hpos : m - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
      have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
      rw [hp0, zero_pow (by decide : 4 ≠ 0), zero_pow hpos, mul_zero]
    rw [hsum0, zero_add, Nat.sub_self, pow_zero, mul_one]
    rfl
  have hnNP : ¬ ((p : ℤ) ∣ NP) := by
    intro hd
    have h0 : (NP : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd NP p).mpr hd
    rw [hNP_mod] at h0
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd P.leadingCoeff p).mp h0)
  have hsqNP : IsSquare (NP : ZMod p) := by rwa [hNP_mod]
  have hClass : InLocalSquareClass p (Polynomial.aeval (1 / (p : ℚ) ^ 4) P) :=
    ⟨1 / (p : ℚ) ^ (2 * m), NP, one_div_ne_zero (pow_ne_zero _ hp_q_ne), hnNP, hsqNP, hEq⟩
  exact ⟨hClass, inLocalSquareClass_ne_zero hClass⟩

/-- **Characteristic-`0` Obstruction Against Sun's Section 3 Input-Dependent `1`-Parameter Mechanism**:
In Section 3 of `hexagon:2612.00791v1`, `1` auxiliary parameter variable `t` suffices in
characteristic `2` because a quaternion algebra `[A(x, t), B)` with `t`-independent second slot `B`
remains non-split locally while `A(x, t)` varies with `(x, t)`. Over `ℚ` (characteristic `0`), even
if `B_i(x) = BN i(x) / BD i(x) ∈ ℚ(x)^×` depends arbitrarily on `x` and `A_i : ℚ → ℚ → ℚ` is an
**arbitrary** function of `(x, T)` (not even required to be rational or algebraic), for every
finite exceptional prime set `S_exc` and threshold `N0 : ℕ`, there exists an odd prime `p > N0`
(`p ∉ S_exc`, `p % 4 = 1`) such that at `x = 1 / p^4 ∈ ℚ \ ℤ`, `B_i(1 / p^4)` is well-defined and
nonzero while `¬ IsLocallyRamifiedOdd p (A_i (1 / p^4) T) (B_i (1 / p^4))` holds universally for
every branch `i : Fin r` and **every** `T ∈ ℚ`. -/
theorem no_3_unknown_input_dependent_x_slot_transplant
    {r : ℕ} (A : Fin r → ℚ → ℚ → ℚ) (BN BD : Fin r → Polynomial ℤ)
    (hBN : ∀ i, BN i ≠ 0) (hBD : ∀ i, BD i ≠ 0)
    (S_exc : Finset ℕ) (N0 : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p ∉ S_exc ∧ p % 4 = 1 ∧
      (1 / (p : ℚ) ^ 4) ∉ Set.range (Int.cast : ℤ → ℚ) ∧
      ∀ (i : Fin r),
        Polynomial.aeval (1 / (p : ℚ) ^ 4) (BN i) ≠ 0 ∧
        Polynomial.aeval (1 / (p : ℚ) ^ 4) (BD i) ≠ 0 ∧
        ∀ T : ℚ,
          ¬ IsLocallyRamifiedOdd p
            (A i (1 / (p : ℚ) ^ 4) T)
            (Polynomial.aeval (1 / (p : ℚ) ^ 4) (BN i) /
              Polynomial.aeval (1 / (p : ℚ) ^ 4) (BD i)) := by
  classical
  let ℱ : Finset (Polynomial ℤ) := Finset.univ.image BN ∪ Finset.univ.image BD
  have hℱ : ∀ f ∈ ℱ, f ≠ 0 := by
    intro f hf
    simp only [ℱ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hBN i
    · exact hBD i
  obtain ⟨p, hp, hp_ne2, hp_gt, hp_mod4, _, hlead_p, _⟩ :=
    exists_completely_split_prime_for_finset ℱ hℱ (max N0 (S_exc.sup id))
  have hp_gt_N0 : N0 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_not_exc : p ∉ S_exc := by
    intro hmem
    have hle : p ≤ S_exc.sup id := Finset.le_sup (f := id) hmem
    have hlt : S_exc.sup id < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    omega
  have hxp_not_int : (1 / (p : ℚ) ^ 4) ∉ Set.range (Int.cast : ℤ → ℚ) := by
    rintro ⟨n, hn⟩
    have hp_gt1 : (1 : ℚ) < (p : ℚ) ^ 4 := by
      have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      have hp2 : (1 : ℚ) < (p : ℚ) ^ 2 := by nlinarith
      have hp4 : ((p : ℚ) ^ 2) ^ 2 = (p : ℚ) ^ 4 := by ring
      nlinarith
    have hpos : (0 : ℚ) < (n : ℚ) := by rw [hn]; positivity
    have hlt1 : (n : ℚ) < 1 := by
      rw [hn]; exact (div_lt_one (by linarith)).mpr hp_gt1
    have hpos_z : 0 < n := by exact_mod_cast hpos
    have hlt1_z : n < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨p, hp, hp_ne2, hp_gt_N0, hp_not_exc, hp_mod4, hxp_not_int, ?_⟩
  intro i
  have hmem_BN : BN i ∈ ℱ :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem BN (Finset.mem_univ i)))
  have hmem_BD : BD i ∈ ℱ :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem BD (Finset.mem_univ i)))
  obtain ⟨hnd_BN, hsq_BN⟩ := hlead_p (BN i) hmem_BN
  obtain ⟨hnd_BD, hsq_BD⟩ := hlead_p (BD i) hmem_BD
  obtain ⟨hClass_BN, hne_BN⟩ :=
    inLocalSquareClass_aeval_inv_fourth_pow hp (BN i) hnd_BN hsq_BN
  obtain ⟨hClass_BD, hne_BD⟩ :=
    inLocalSquareClass_aeval_inv_fourth_pow hp (BD i) hnd_BD hsq_BD
  refine ⟨hne_BN, hne_BD, fun T => ?_⟩
  exact not_isLocallyRamifiedOdd_right_of_inLocalSquareClass
    (inLocalSquareClass_div hp hClass_BN hClass_BD)

end TruthMines.UniversalDiophantineRationals
