import TruthMines.Core.Analysis.Polynomial.PolarDerivative
import TruthMines.Core.Analysis.Polynomial.GraceSzego
import TruthMines.HigherDerivativeSendovAsymptotics.HigherDerivativeRadius

/-!
# Multiplicity-Refined Peripheral-Zero Higher-Derivative Sendov Disks via Szegő Composition & Polar Derivatives

This module establishes the arbitrary-multiplicity Meir–Sharma higher-derivative peripheral-zero
disk theorem (Meir and Sharma, *Pacific J. Math.* **31** (1969), 459–467, Lemma 1; Sendov,
*Serdica Math. J.* **28** (2002), 283–304; Uluchev, *Constructive Theory of Functions, Varna 2002*
(2003), p. 444) by combining iterated Gauss–Lucas root confinement, Szegő binomial composition,
and Laguerre polar derivatives from `TruthMines.Core.Analysis.Polynomial.{PolarDerivative,GraceSzego}`:

* **Szegő Composition & Reciprocal Polar-Derivative Representation** (`higherDeriv_X_pow_mul_eq_szegoComposition`,
  `iterPolarDerivZero_reciprocal_eq`):
  For any polynomial `G : ℂ[X]` of degree `n - ν` (`1 ≤ ν ≤ s < n`) and `d := n - s`,
  `higherDeriv s (X ^ ν * G) = Polynomial.szegoComposition d (higherDeriv (s - ν) G) B`, and on
  degree-`d` reciprocal polynomials this coefficient multiplier coincides with `ν` iterated
  applications of `Polynomial.polarDeriv (n - step) 0`.
* **Meir–Sharma Multiplicity-`ν` Peripheral-Zero Disk Theorem**
  (`meir_sharma_multiplicity_peripheral_disk`, `meir_sharma_multiplicity_peripheral_dist_le`):
  If `p : ℂ[X]` is a degree-`n` unit-disk polynomial, `1 ≤ ν ≤ s < n`, `‖a‖ = 1`, and
  `(X - C a) ^ ν ∣ p`, then `higherDeriv s p` has a complex root `ζ` satisfying
  `‖ζ - ((ν : ℝ) / (s + 1 : ℝ)) • a‖ ≤ 1 - (ν : ℝ) / (s + 1 : ℝ)`, and hence
  `minHigherDerivDist s p a ≤ 2 * (s + 1 - ν : ℝ) / (s + 1 : ℝ)`.
* **Exact Sharpness for All `(s, ν)`** (`meir_sharma_multiplicity_sharp`):
  For every `1 ≤ ν ≤ s`, the unit-circle polynomial `(X - 1) ^ ν * (X + 1) ^ (s + 1 - ν)` of degree
  `s + 1` satisfies `(X - 1) ^ ν ∣ p` and attains `minHigherDerivDist s p 1 = 2 * (s + 1 - ν) / (s + 1)`
  with exact equality.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.HigherDerivativeSendovAsymptotics

/-! ## Coefficient formulas for `higherDeriv` and Szegő / polar-derivative representations -/

/-- Coefficient `k` of the `r`-th formal derivative `higherDeriv r P`. -/
theorem coeff_higherDeriv (r : ℕ) (P : ℂ[X]) (k : ℕ) :
    (higherDeriv r P).coeff k =
      (((k + r).factorial : ℂ) / (k.factorial : ℂ)) * P.coeff (k + r) := by
  induction r generalizing k with
  | zero =>
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hk]
  | succ r ih =>
    rw [higherDeriv_succ, coeff_derivative, ih (k + 1)]
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hfac : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hidx : k + 1 + r = k + (r + 1) := by omega
    rw [hidx, hfac]
    field_simp [hk_ne]

private def meirSharmaMultiplierPoly (d s ν : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    C ((((k + s).factorial : ℂ) / ((k + s - ν).factorial : ℂ)) * (d.choose k : ℂ)) * X ^ k

/-- **Szegő Binomial Composition Representation of `(X^ν G)^{(s)}`**:
for `1 ≤ ν ≤ s < n`, `d = n - s`, and `G.natDegree ≤ n - ν`, `higherDeriv s (X ^ ν * G)` equals the
degree-`d` Szegő composition of `higherDeriv (s - ν) G` with `meirSharmaMultiplierPoly d s ν`. -/
theorem higherDeriv_X_pow_mul_eq_szegoComposition {n s ν : ℕ} (hνs : ν ≤ s) (hsn : s < n)
    {G : ℂ[X]} (hG_deg : G.natDegree ≤ n - ν) :
    higherDeriv s (X ^ ν * G) =
      Polynomial.szegoComposition (n - s) (higherDeriv (s - ν) G)
        (meirSharmaMultiplierPoly (n - s) s ν) := by
  set d : ℕ := n - s
  ext k
  rw [Polynomial.coeff_szegoComposition]
  by_cases hkd : k ≤ d
  · rw [ite_eq_left hkd, coeff_higherDeriv, coeff_higherDeriv]
    have hmul_coeff : (X ^ ν * G).coeff (k + s) = G.coeff (k + (s - ν)) := by
      have hsplit : k + s = ν + (k + (s - ν)) := by omega
      rw [hsplit, mul_comm (X ^ ν) G, coeff_mul_X_pow']
      simp
    have hB_coeff :
        (meirSharmaMultiplierPoly d s ν).coeff k =
          (((k + s).factorial : ℂ) / ((k + s - ν).factorial : ℂ)) * (d.choose k : ℂ) := by
      unfold meirSharmaMultiplierPoly
      have hsum :
          (∑ j ∈ Finset.range (d + 1),
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff k =
          ∑ j ∈ Finset.range (d + 1),
            (C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff k := by
        simpa only [lcoeff_apply] using map_sum (lcoeff ℂ k)
          (fun j =>
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j)
          (Finset.range (d + 1))
      rw [hsum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hmul_coeff, hB_coeff]
    have hsub : k + s - ν = k + (s - ν) := by omega
    rw [hsub]
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hksν_ne : ((k + (s - ν)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (d.choose k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
    field_simp [hk_ne, hksν_ne, hch_ne]
  · rw [ite_eq_right hkd, coeff_higherDeriv]
    have hgt : n < k + s := by omega
    have hmul_zero : (X ^ ν * G).coeff (k + s) = 0 := by
      by_cases hG0 : G = 0
      · simp [hG0]
      · apply coeff_eq_zero_of_natDegree_lt
        have hdeg : (X ^ ν * G).natDegree ≤ n := by
          rw [natDegree_mul (pow_ne_zero ν X_ne_zero) hG0, natDegree_X_pow]
          omega
        omega
    rw [hmul_zero, mul_zero]

/-- Degree-`d` reciprocal polynomial `∑ j ∈ range (d + 1), C (P.coeff (d - j)) * X ^ j`. -/
def reciprocalPoly (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (P.coeff (d - j)) * X ^ j

/-- Iterated order-descending Laguerre polar derivative at pole `0`: applies
`Polynomial.polarDeriv (N - step) 0` for `step = 0, …, m - 1`. -/
def iterPolarDerivZero : ℕ → ℕ → ℂ[X] → ℂ[X]
  | 0, _, P => P
  | m + 1, N, P => iterPolarDerivZero m (N - 1) (Polynomial.polarDeriv N 0 P)

private lemma coeff_reciprocalPoly (d : ℕ) (P : ℂ[X]) (j : ℕ) :
    (reciprocalPoly d P).coeff j = if j ≤ d then P.coeff (d - j) else 0 := by
  unfold reciprocalPoly
  have hsum :
      (∑ i ∈ Finset.range (d + 1), C (P.coeff (d - i)) * X ^ i).coeff j =
        ∑ i ∈ Finset.range (d + 1), (C (P.coeff (d - i)) * X ^ i).coeff j := by
    simpa only [lcoeff_apply] using map_sum (lcoeff ℂ j)
      (fun i => C (P.coeff (d - i)) * X ^ i) (Finset.range (d + 1))
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private lemma coeff_iterPolarDerivZero :
    ∀ (m N : ℕ) (P : ℂ[X]) (j : ℕ), j + m ≤ N →
      (iterPolarDerivZero m N P).coeff j =
        (((N - j).factorial : ℂ) / ((N - j - m).factorial : ℂ)) * P.coeff j
  | 0, N, P, j, _ => by
      have hne : ((N - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [iterPolarDerivZero, div_self hne]
  | m + 1, N, P, j, hjm => by
      rw [iterPolarDerivZero, coeff_iterPolarDerivZero m (N - 1) _ j (by omega)]
      rw [Polynomial.coeff_polarDeriv]
      simp only [zero_mul, mul_zero, add_zero]
      have hjN : j < N := by omega
      have hsub_cast : (((N : ℤ) - (j : ℤ) : ℂ)) = ((N - j : ℕ) : ℂ) := by
        rw [Nat.cast_sub (Nat.le_of_lt hjN)]
        push_cast
        rfl
      rw [hsub_cast]
      have hsub1 : N - 1 - j = N - j - 1 := by omega
      have hsub2 : N - j - 1 - m = N - j - (m + 1) := by omega
      rw [hsub1, hsub2]
      have hfac : ((N - j).factorial : ℂ) = ((N - j : ℕ) : ℂ) * ((N - j - 1).factorial : ℂ) := by
        have hpos : N - j ≠ 0 := by omega
        exact_mod_cast (Nat.mul_factorial_pred hpos).symm
      have hden_ne : ((N - j - (m + 1)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      field_simp [hden_ne]

/-- **Polar-Derivative / Szegő Reciprocal Duality**: on degree-`d` reciprocal polynomials
(`d = n - s`, `1 ≤ ν ≤ s < n`), `reciprocalPoly d (higherDeriv s (X ^ ν * G))` equals `ν`
iterated applications of `Polynomial.polarDeriv (n - step) 0` to
`reciprocalPoly d (higherDeriv (s - ν) G)`. -/
theorem iterPolarDerivZero_reciprocal_eq {n s ν : ℕ} (hνs : ν ≤ s) (hsn : s < n)
    {G : ℂ[X]} (hG_deg : G.natDegree ≤ n - ν) :
    iterPolarDerivZero ν n (reciprocalPoly (n - s) (higherDeriv (s - ν) G)) =
      reciprocalPoly (n - s) (higherDeriv s (X ^ ν * G)) := by
  set d : ℕ := n - s
  ext j
  by_cases hjd : j ≤ d
  · rw [coeff_iterPolarDerivZero ν n _ j (by omega), coeff_reciprocalPoly, coeff_reciprocalPoly,
      ite_eq_left hjd, ite_eq_left hjd, higherDeriv_X_pow_mul_eq_szegoComposition hνs hsn hG_deg,
      Polynomial.coeff_szegoComposition, ite_eq_left (Nat.sub_le d j)]
    have hB_coeff :
        (meirSharmaMultiplierPoly d s ν).coeff (d - j) =
          (((d - j + s).factorial : ℂ) / ((d - j + s - ν).factorial : ℂ)) *
            (d.choose (d - j) : ℂ) := by
      unfold meirSharmaMultiplierPoly
      have hsum :
          (∑ i ∈ Finset.range (d + 1),
            C ((((i + s).factorial : ℂ) / ((i + s - ν).factorial : ℂ)) * (d.choose i : ℂ)) *
              X ^ i).coeff (d - j) =
          ∑ i ∈ Finset.range (d + 1),
            (C ((((i + s).factorial : ℂ) / ((i + s - ν).factorial : ℂ)) * (d.choose i : ℂ)) *
              X ^ i).coeff (d - j) := by
        simpa only [lcoeff_apply] using map_sum (lcoeff ℂ (d - j))
          (fun i =>
            C ((((i + s).factorial : ℂ) / ((i + s - ν).factorial : ℂ)) * (d.choose i : ℂ)) *
              X ^ i)
          (Finset.range (d + 1))
      rw [hsum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hB_coeff]
    have h1 : d - j + s = n - j := by omega
    rw [h1]
    have hch_ne : ((n - s).choose ((n - s) - j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le (n - s) j)).ne'
    have hden_ne : ((n - j - ν).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp [d] at *
    field_simp [hch_ne, hden_ne]
  · have hzero_above :
        ∀ (m N : ℕ) (Q : ℂ[X]), (∀ i > d, Q.coeff i = 0) →
          (iterPolarDerivZero m N Q).coeff j = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ Q hQ
        exact hQ j (by omega)
      | succ m ih =>
        intro N Q hQ
        rw [iterPolarDerivZero]
        apply ih (N - 1)
        intro i hi
        rw [Polynomial.coeff_polarDeriv, hQ i hi, hQ (i + 1) (by omega)]
        simp
    rw [hzero_above ν n, coeff_reciprocalPoly, ite_eq_right hjd]
    intro i hi
    rw [coeff_reciprocalPoly, ite_eq_right (by omega)]

/-! ## Half-plane / tangent-disk inversion and logarithmic derivative at `0` -/

private lemma half_le_re_inv_of_mem_closedBall_one {w : ℂ} (hw0 : w ≠ 0)
    (hw : w ∈ Metric.closedBall (1 : ℂ) 1) :
    (1 / 2 : ℝ) ≤ (w⁻¹).re := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hw_sq_le : ‖w - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w - 1)]
  have hnorm_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hexp : ‖w - 1‖ ^ 2 = Complex.normSq w - 2 * w.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have hre_ge : Complex.normSq w ≤ 2 * w.re := by linarith
  rw [Complex.inv_re, le_div_iff₀ hnorm_pos]
  linarith

private lemma norm_sub_le_of_re_inv_ge {w : ℂ} (hw0 : w ≠ 0) {R : ℝ} (hR : 0 < R)
    (hre : 1 / (2 * R) ≤ (w⁻¹).re) :
    ‖w - (R : ℂ)‖ ≤ R := by
  have hnorm_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  rw [Complex.inv_re, div_le_div_iff₀ (by positivity) hnorm_pos] at hre
  have hsq : ‖w - (R : ℂ)‖ ^ 2 ≤ R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hns : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply]
      ring
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  nlinarith [norm_nonneg (w - (R : ℂ))]

private lemma eq_zero_of_pow_eq_zero_complex {x : ℂ} {k : ℕ} (h : x ^ k = 0) : x = 0 := by
  by_contra hx
  exact pow_ne_zero k hx h

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ[X]) :
    derivative (∏ j ∈ s, f j) = ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    have her : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxi, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxi, hxs⟩
      · rintro (rfl | ⟨hxi, hxs⟩)
        · exact ⟨fun h => ha (h ▸ hi), Or.inl rfl⟩
        · exact ⟨hxi, Or.inr hxs⟩
    rw [her, Finset.prod_insert ha_not]
    ring

private lemma coeff_one_div_coeff_zero_eq_neg_sum_inv {d : ℕ} {P : ℂ[X]}
    (hP_ne : P ≠ 0) (_hP_deg : P.natDegree = d) (hP0 : P.eval 0 ≠ 0)
    {r : Fin d → ℂ} (hfac : P = C P.leadingCoeff * ∏ j : Fin d, (X - C (r j))) :
    P.coeff 1 / P.coeff 0 = -∑ j : Fin d, (r j)⁻¹ := by
  have hderiv_zero : (derivative P).eval 0 = P.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  have heval_zero : P.eval 0 = P.coeff 0 := (coeff_zero_eq_eval_zero P).symm
  rw [← hderiv_zero, ← heval_zero]
  have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  -- Compute derivative of product directly
  have hP0_eq : P.eval 0 = P.leadingCoeff * ∏ j : Fin d, (-r j) := by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp
  have hall_ne : (∏ j : Fin d, (-r j)) ≠ 0 := by
    intro h0
    apply hP0
    rw [hP0_eq, h0, mul_zero]
  have hr_ne : ∀ j : Fin d, r j ≠ 0 := by
    intro j hj0
    apply hall_ne
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj0]
  have hderiv_eq :
      (derivative P).eval 0 =
        P.leadingCoeff * ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, (-r j) := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, eval_mul, eval_C, derivative_finset_prod, eval_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_X_sub_C, one_mul, eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp
  rw [hderiv_eq, hP0_eq, mul_div_mul_left _ _ hlc_ne]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit : (∏ j : Fin d, (-r j)) = (-r i) * ∏ j ∈ Finset.univ.erase i, (-r j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => -r j) (Finset.mem_univ i)).symm
  have herase_ne : (∏ j ∈ Finset.univ.erase i, (-r j)) ≠ 0 :=
    right_ne_zero_of_mul (hsplit ▸ hall_ne)
  have hri : r i ≠ 0 := hr_ne i
  rw [hsplit]
  field_simp [hri, herase_ne]

private lemma isRoot_higherDeriv_of_pow_succ_dvd (a : ℂ) :
    ∀ (s : ℕ) (q : ℂ[X]), (higherDeriv s ((X - C a) ^ (s + 1) * q)).IsRoot a
  | 0, q => by simp [IsRoot.def]
  | s + 1, q => by
      rw [higherDeriv_succ']
      have hderiv :
          derivative ((X - C a) ^ (s + 2) * q) =
            (X - C a) ^ (s + 1) * (C ((s + 2 : ℕ) : ℂ) * q + (X - C a) * derivative q) := by
        rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
        have hpow : (X - C a) ^ (s + 1 + 1 - 1) = (X - C a) ^ (s + 1) := by rfl
        have hpow2 : (X - C a) ^ (s + 2) = (X - C a) ^ (s + 1) * (X - C a) := by
          rw [pow_succ]
        rw [hpow, hpow2]
        push_cast
        ring
      rw [hderiv]
      exact isRoot_higherDeriv_of_pow_succ_dvd a s _

/-! ## Core exact-multiplicity Meir–Sharma lemma and full theorem -/

private lemma meir_sharma_exact_multiplicity {n s ν : ℕ} {p g : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly n p) (_hν1 : 1 ≤ ν) (hνs : ν ≤ s) (hsn : s < n)
    (ha_norm : ‖a‖ = 1) (hp_eq : p = (X - C a) ^ ν * g) (hga : g.eval a ≠ 0) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧
      ‖ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a‖ ≤ 1 - (ν : ℝ) / ((s : ℝ) + 1) := by
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha_norm
    norm_num at ha_norm
  have hneg_a_ne : -a ≠ 0 := neg_ne_zero.mpr ha_ne
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp.1)
  have hg_deg : g.natDegree = n - ν := by
    have hdeg := hp.2.1
    rw [hp_eq, natDegree_mul (pow_ne_zero ν (X_sub_C_ne_zero a)) hg_ne,
      natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
    omega
  -- Coordinate reflection L(X) = -a X + a (so z = a (1 - w))
  let L : ℂ[X] := C (-a) * X + C a
  let G : ℂ[X] := g.comp L
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [natDegree_add_C, natDegree_C_mul hneg_a_ne, natDegree_X]
  have hG_deg : G.natDegree = n - ν := by
    dsimp [G]
    rw [natDegree_comp, hg_deg, hL_deg, mul_one]
  have hG_ne : G ≠ 0 := by
    intro h0
    have hev : G.eval 0 = 0 := by simp [h0]
    dsimp [G, L] at hev
    rw [eval_comp] at hev
    simp [hga] at hev
  have hG_roots : ∀ w ∈ G.rootSet ℂ, w ∈ Metric.closedBall (1 : ℂ) 1 := by
    intro w hw
    rw [mem_rootSet_of_ne hG_ne, coe_aeval_eq_eval] at hw
    dsimp [G, L] at hw
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C] at hw
    have hp_root : p.IsRoot (-a * w + a) := by
      rw [hp_eq, IsRoot.def, eval_mul, hw, mul_zero]
    have hnorm_le : ‖-a * w + a‖ ≤ 1 := hp.2.2 _ hp_root
    have hfac : -a * w + a = -a * (w - 1) := by ring
    rw [hfac, norm_mul, norm_neg, ha_norm, one_mul] at hnorm_le
    rwa [Metric.mem_closedBall, dist_eq_norm]
  -- Relate (higherDeriv s p).IsRoot (a * (1 - w)) to (higherDeriv s (X ^ ν * G)).IsRoot w
  have hpL_eq : p.comp L = C ((-a) ^ ν) * (X ^ ν * G) := by
    rw [hp_eq, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    have hlin : L - C a = C (-a) * X := by
      dsimp [L]
      ring
    rw [hlin, mul_pow, ← C_pow, mul_assoc]
  let d : ℕ := n - s
  have hd_pos : 1 ≤ d := by omega
  let F₁ : ℂ[X] := higherDeriv (s - ν) G
  let F₂ : ℂ[X] := higherDeriv s (X ^ ν * G)
  have hF₁_ne : F₁ ≠ 0 := higherDeriv_ne_zero hG_ne (by omega)
  have hF₁_deg : F₁.natDegree = d := by
    dsimp [F₁]
    rw [natDegree_higherDeriv hG_ne (by omega), hG_deg]
    omega
  have hXG_ne : X ^ ν * G ≠ 0 := mul_ne_zero (pow_ne_zero ν X_ne_zero) hG_ne
  have hXG_deg : (X ^ ν * G).natDegree = n := by
    rw [natDegree_mul (pow_ne_zero ν X_ne_zero) hG_ne, natDegree_X_pow, hG_deg]
    omega
  have hF₂_ne : F₂ ≠ 0 := higherDeriv_ne_zero hXG_ne (by omega)
  have hF₂_deg : F₂.natDegree = d := by
    dsimp [F₂]
    rw [natDegree_higherDeriv hXG_ne (by omega), hXG_deg]
  -- Apply GraceSzego's iterated Gauss-Lucas theorem on Metric.closedBall 1 1
  have hF₁_roots : ∀ γ ∈ F₁.rootSet ℂ, γ ∈ Metric.closedBall (1 : ℂ) 1 :=
    Polynomial.rootSet_iterate_derivative_subset_closedBall G 1 1 hG_roots (s - ν)
  -- Apply GraceSzego's Szego composition identity
  have hF₂_szego :
      F₂ = Polynomial.szegoComposition d F₁ (meirSharmaMultiplierPoly d s ν) :=
    higherDeriv_X_pow_mul_eq_szegoComposition hνs hsn (le_of_eq hG_deg)
  let R₀ : ℝ := 1 - (ν : ℝ) / ((s : ℝ) + 1)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hR₀_eq : R₀ = ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) := by
    dsimp [R₀]
    field_simp [hs1_pos.ne']
  have hnum_pos : (0 : ℝ) < (s : ℝ) + 1 - (ν : ℝ) := by
    have hle : (ν : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hνs
    linarith
  have hR₀_pos : 0 < R₀ := by
    rw [hR₀_eq]
    exact div_pos hnum_pos hs1_pos
  -- Suffices to find a root w of F₂ with ‖w - R₀‖ ≤ R₀
  suffices h_w : ∃ w : ℂ, F₂.IsRoot w ∧ ‖w - (R₀ : ℂ)‖ ≤ R₀ by
    obtain ⟨w, hw_root, hw_dist⟩ := h_w
    refine ⟨a * (1 - w), ?_, ?_⟩
    · have hcomp_deriv := higherDeriv_comp_C_mul_X_add_C s (-a) a p
      change higherDeriv s (p.comp L) = C ((-a) ^ s) * (higherDeriv s p).comp L at hcomp_deriv
      rw [hpL_eq, higherDeriv_C_mul] at hcomp_deriv
      have hev := congrArg (fun Q : ℂ[X] => Q.eval w) hcomp_deriv
      simp only [eval_mul, eval_C, eval_comp, L, eval_add, eval_X] at hev
      change (-a) ^ ν * F₂.eval w = (-a) ^ s * (higherDeriv s p).eval (-a * w + a) at hev
      rw [hw_root.eq_zero, mul_zero] at hev
      have hpow_ne : (-a) ^ s ≠ 0 := pow_ne_zero s hneg_a_ne
      have hz0 : (higherDeriv s p).eval (-a * w + a) = 0 :=
        (mul_eq_zero.mp hev.symm).resolve_left hpow_ne
      have hrew : a * (1 - w) = -a * w + a := by ring
      rw [IsRoot.def, hrew]
      exact hz0
    · have hsub :
          a * (1 - w) - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a =
            -a * (w - (R₀ : ℂ)) := by
        dsimp [R₀]
        push_cast
        ring
      rw [hsub, norm_mul, norm_neg, ha_norm, one_mul]
      exact hw_dist
  -- Split on whether F₁(0) = 0
  by_cases hF₁0 : F₁.eval 0 = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hF₂_szego, Polynomial.coeff_szegoComposition,
        ite_eq_left (Nat.zero_le d)]
      rw [← coeff_zero_eq_eval_zero] at hF₁0
      simp [hF₁0]
    · simp [Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]
  · -- F₁(0) ≠ 0: compare logarithmic derivatives of F₁ and F₂ at 0 via coeff_szegoComposition
    have hF₁c0 : F₁.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    have hB0 :
        (meirSharmaMultiplierPoly d s ν).coeff 0 =
          ((s.factorial : ℂ) / ((s - ν).factorial : ℂ)) * (d.choose 0 : ℂ) := by
      unfold meirSharmaMultiplierPoly
      have hsum :
          (∑ j ∈ Finset.range (d + 1),
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff 0 =
          ∑ j ∈ Finset.range (d + 1),
            (C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff 0 := by
        simpa only [lcoeff_apply] using map_sum (lcoeff ℂ 0)
          (fun j =>
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j)
          (Finset.range (d + 1))
      rw [hsum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
      simp
    have hB1 :
        (meirSharmaMultiplierPoly d s ν).coeff 1 =
          (((s + 1).factorial : ℂ) / ((s + 1 - ν).factorial : ℂ)) * (d.choose 1 : ℂ) := by
      unfold meirSharmaMultiplierPoly
      have hsum :
          (∑ j ∈ Finset.range (d + 1),
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff 1 =
          ∑ j ∈ Finset.range (d + 1),
            (C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j).coeff 1 := by
        simpa only [lcoeff_apply] using map_sum (lcoeff ℂ 1)
          (fun j =>
            C ((((j + s).factorial : ℂ) / ((j + s - ν).factorial : ℂ)) * (d.choose j : ℂ)) *
              X ^ j)
          (Finset.range (d + 1))
      rw [hsum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
      rw [show 1 + s = s + 1 by omega]
    have hF₂c0_eq :
        F₂.coeff 0 = ((s.factorial : ℂ) / ((s - ν).factorial : ℂ)) * F₁.coeff 0 := by
      rw [hF₂_szego, Polynomial.coeff_szegoComposition, ite_eq_left (Nat.zero_le d), hB0]
      simp [mul_comm]
    have hF₂c1_eq :
        F₂.coeff 1 =
          (((s + 1).factorial : ℂ) / ((s + 1 - ν).factorial : ℂ)) * F₁.coeff 1 := by
      rw [hF₂_szego, Polynomial.coeff_szegoComposition, ite_eq_left hd_pos, hB1]
      have hch1 : (d.choose 1 : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hd_pos).ne'
      field_simp [hch1]
    have hsf_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hsνf_ne : ((s - ν).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hF₂0 : F₂.eval 0 ≠ 0 := by
      rw [← coeff_zero_eq_eval_zero, hF₂c0_eq]
      exact mul_ne_zero (div_ne_zero hsf_ne hsνf_ne) hF₁c0
    have hratio :
        F₂.coeff 1 / F₂.coeff 0 =
          (((s + 1 : ℕ) : ℂ) / ((s + 1 - ν : ℕ) : ℂ)) * (F₁.coeff 1 / F₁.coeff 0) := by
      rw [hF₂c1_eq, hF₂c0_eq]
      have hfac_num : ((s + 1).factorial : ℂ) = ((s + 1 : ℕ) : ℂ) * (s.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ s
      have hsub_succ : s + 1 - ν = (s - ν) + 1 := by omega
      have hfac_den :
          ((s + 1 - ν).factorial : ℂ) =
            ((s + 1 - ν : ℕ) : ℂ) * ((s - ν).factorial : ℂ) := by
        rw [hsub_succ, Nat.factorial_succ]
        push_cast
        ring
      have hs1ν_ne : ((s + 1 - ν : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac_num, hfac_den]
      field_simp [hsf_ne, hsνf_ne, hs1ν_ne, hF₁c0]
    -- Factor F₁ and F₂ over Fin d
    obtain ⟨γ, hF₁_fac⟩ := exists_fin_roots_of_natDegree d hF₁_ne hF₁_deg
    obtain ⟨ω, hF₂_fac⟩ := exists_fin_roots_of_natDegree d hF₂_ne hF₂_deg
    have hF₁_lc : F₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF₁_ne
    have hF₂_lc : F₂.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF₂_ne
    have hsum₁ := coeff_one_div_coeff_zero_eq_neg_sum_inv hF₁_ne hF₁_deg hF₁0 hF₁_fac
    have hsum₂ := coeff_one_div_coeff_zero_eq_neg_sum_inv hF₂_ne hF₂_deg hF₂0 hF₂_fac
    rw [hsum₁, hsum₂] at hratio
    have hsum_eq :
        ∑ j : Fin d, (ω j)⁻¹ =
          (((s + 1 : ℕ) : ℂ) / ((s + 1 - ν : ℕ) : ℂ)) * ∑ j : Fin d, (γ j)⁻¹ := by
      linear_combination -hratio
    have hre_sum_γ : ((d : ℝ) / 2) ≤ ∑ j : Fin d, ((γ j)⁻¹).re := by
      have hpt : ∀ j : Fin d, (1 / 2 : ℝ) ≤ ((γ j)⁻¹).re := by
        intro j
        have hγ_root : F₁.IsRoot (γ j) := by
          conv_lhs => rw [hF₁_fac]
          rw [isRoot_C_mul_prod_X_sub_C_iff hF₁_lc]
          exact ⟨j, rfl⟩
        have hγ_ne0 : γ j ≠ 0 := by
          intro h0
          apply hF₁0
          simpa [h0] using hγ_root.eq_zero
        have hγ_ball : γ j ∈ Metric.closedBall (1 : ℂ) 1 :=
          hF₁_roots (γ j) ((mem_rootSet_of_ne hF₁_ne).mpr (by simpa using hγ_root.eq_zero))
        exact half_le_re_inv_of_mem_closedBall_one hγ_ne0 hγ_ball
      calc
        (d : ℝ) / 2 = ∑ _j : Fin d, (1 / 2 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ ∑ j : Fin d, ((γ j)⁻¹).re := Finset.sum_le_sum (fun j _ => hpt j)
    have hre_sum_ω :
        (d : ℝ) * (1 / (2 * R₀)) ≤ ∑ j : Fin d, ((ω j)⁻¹).re := by
      have hcast_real :
          (((s + 1 : ℕ) : ℂ) / ((s + 1 - ν : ℕ) : ℂ)) =
            ((((s : ℝ) + 1) / ((s : ℝ) + 1 - (ν : ℝ)) : ℝ) : ℂ) := by
        rw [Nat.cast_sub (by omega : ν ≤ s + 1)]
        push_cast
        rfl
      have hre_eq := congrArg Complex.re hsum_eq
      rw [hcast_real, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre_eq
      rw [hre_eq]
      have hR₀_inv :
          1 / (2 * R₀) = (((s : ℝ) + 1) / ((s : ℝ) + 1 - (ν : ℝ))) * (1 / 2) := by
        rw [hR₀_eq]
        field_simp [hnum_pos.ne', hs1_pos.ne']
      rw [hR₀_inv]
      have hratio_nn : 0 ≤ ((s : ℝ) + 1) / ((s : ℝ) + 1 - (ν : ℝ)) :=
        div_nonneg hs1_pos.le hnum_pos.le
      have hmul := mul_le_mul_of_nonneg_left hre_sum_γ hratio_nn
      linarith
    -- Pick j₀ : Fin d maximizing ((ω j)⁻¹).re
    have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin d => ((ω j)⁻¹).re) huniv_ne
    have hj₀_ge : 1 / (2 * R₀) ≤ ((ω j₀)⁻¹).re := by
      have hsum_ub :
          ∑ j : Fin d, ((ω j)⁻¹).re ≤ (d : ℝ) * ((ω j₀)⁻¹).re := by
        calc
          ∑ j : Fin d, ((ω j)⁻¹).re ≤ ∑ _j : Fin d, ((ω j₀)⁻¹).re :=
            Finset.sum_le_sum (fun j hj => hj₀_max j hj)
          _ = (d : ℝ) * ((ω j₀)⁻¹).re := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      exact le_of_mul_le_mul_left (le_trans hre_sum_ω hsum_ub) hd_real_pos
    have hω_root : F₂.IsRoot (ω j₀) := by
      conv_lhs => rw [hF₂_fac]
      rw [isRoot_C_mul_prod_X_sub_C_iff hF₂_lc]
      exact ⟨j₀, rfl⟩
    have hω_ne0 : ω j₀ ≠ 0 := by
      intro h0
      apply hF₂0
      simpa [h0] using hω_root.eq_zero
    exact ⟨ω j₀, hω_root, norm_sub_le_of_re_inv_ge hω_ne0 hR₀_pos hj₀_ge⟩

/-- **Meir–Sharma Multiplicity-Refined Peripheral-Zero Disk Theorem**:
for any degree-`n` unit-disk polynomial `p`, derivative order `1 ≤ s < n`, multiplicity
`1 ≤ ν ≤ s`, and peripheral zero `a` (`‖a‖ = 1`) with `(X - C a) ^ ν ∣ p`, `higherDeriv s p`
has a complex root inside the tangent closed disk
`D((ν / (s + 1)) a, 1 - ν / (s + 1))`. -/
theorem meir_sharma_multiplicity_peripheral_disk {n s ν : ℕ} {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly n p) (hν1 : 1 ≤ ν) (hνs : ν ≤ s) (hsn : s < n)
    (ha_norm : ‖a‖ = 1) (hdvd : (X - C a) ^ ν ∣ p) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧
      ‖ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a‖ ≤ 1 - (ν : ℝ) / ((s : ℝ) + 1) := by
  let ν' : ℕ := p.rootMultiplicity a
  have hν_le : ν ≤ ν' := (Polynomial.le_rootMultiplicity_iff hp.1).mpr hdvd
  obtain ⟨g, hp_eq, hnot_dvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.1 a
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  by_cases hgt : s < ν'
  · -- Multiplicity ≥ s + 1: a itself is a root of p^{(s)} and lies on the boundary of the disk
    have hpow_split : ∃ k : ℕ, ν' = (s + 1) + k := Nat.exists_eq_add_of_le hgt
    obtain ⟨k, hk⟩ := hpow_split
    have hp_eq' : p = (X - C a) ^ (s + 1) * ((X - C a) ^ k * g) := by
      rw [hp_eq]
      change (X - C a) ^ ν' * g = _
      rw [hk, pow_add, mul_assoc]
    have ha_sroot : (higherDeriv s p).IsRoot a := by
      rw [hp_eq']
      exact isRoot_higherDeriv_of_pow_succ_dvd a s _
    refine ⟨a, ha_sroot, ?_⟩
    have hsub :
        a - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a =
          (((1 - (ν : ℝ) / ((s : ℝ) + 1) : ℝ)) : ℂ) * a := by
      push_cast
      ring
    have hrad_nn : 0 ≤ 1 - (ν : ℝ) / ((s : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hs1_pos]
      have : (ν : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hνs
      linarith
    rw [hsub, norm_mul, ha_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hrad_nn]
  · -- ν ≤ ν' ≤ s: apply exact-multiplicity lemma at ν' and use nested tangent-disk inclusion
    have hν's : ν' ≤ s := le_of_not_gt hgt
    have hga : g.eval a ≠ 0 := by
      intro h0
      exact hnot_dvd (dvd_iff_isRoot.mpr h0)
    obtain ⟨ζ, hζ_root, hζ_ball⟩ :=
      meir_sharma_exact_multiplicity hp (le_trans hν1 hν_le) hν's hsn ha_norm hp_eq hga
    refine ⟨ζ, hζ_root, ?_⟩
    have hsplit :
        ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a =
          (ζ - (((ν' : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a) +
            (((((ν' : ℝ) - (ν : ℝ)) / ((s : ℝ) + 1) : ℝ)) : ℂ) * a := by
      push_cast
      ring
    have hdiff_nn : 0 ≤ ((ν' : ℝ) - (ν : ℝ)) / ((s : ℝ) + 1) := by
      apply div_nonneg _ hs1_pos.le
      have : (ν : ℝ) ≤ (ν' : ℝ) := Nat.cast_le.mpr hν_le
      linarith
    calc
      ‖ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a‖
          ≤ ‖ζ - (((ν' : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a‖ +
              ‖(((((ν' : ℝ) - (ν : ℝ)) / ((s : ℝ) + 1) : ℝ)) : ℂ) * a‖ := by
            rw [hsplit]
            exact norm_add_le _ _
      _ ≤ (1 - (ν' : ℝ) / ((s : ℝ) + 1)) + (((ν' : ℝ) - (ν : ℝ)) / ((s : ℝ) + 1)) := by
            rw [norm_mul, ha_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            linarith
      _ = 1 - (ν : ℝ) / ((s : ℝ) + 1) := by ring

/-- **Multiplicity-Refined Peripheral-Zero Higher-Derivative Sendov Distance Bound**:
under the hypotheses of `meir_sharma_multiplicity_peripheral_disk`,
`minHigherDerivDist s p a ≤ 2 * (s + 1 - ν) / (s + 1)`. -/
theorem meir_sharma_multiplicity_peripheral_dist_le {n s ν : ℕ} {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly n p) (hν1 : 1 ≤ ν) (hνs : ν ≤ s) (hsn : s < n)
    (ha_norm : ‖a‖ = 1) (hdvd : (X - C a) ^ ν ∣ p) :
    minHigherDerivDist s p a ≤ 2 * ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) := by
  obtain ⟨ζ, hζ_root, hζ_ball⟩ :=
    meir_sharma_multiplicity_peripheral_disk hp hν1 hνs hsn ha_norm hdvd
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hrad_nn : 0 ≤ 1 - (ν : ℝ) / ((s : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hs1_pos]
    have : (ν : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hνs
    linarith
  have hsplit :
      a - ζ =
        (((1 - (ν : ℝ) / ((s : ℝ) + 1) : ℝ)) : ℂ) * a -
          (ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a) := by
    push_cast
    ring
  calc
    minHigherDerivDist s p a ≤ ‖a - ζ‖ := minHigherDerivDist_le_of_isRoot hζ_root
    _ ≤ ‖(((1 - (ν : ℝ) / ((s : ℝ) + 1) : ℝ)) : ℂ) * a‖ +
          ‖ζ - (((ν : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) * a‖ := by
        rw [hsplit]
        exact norm_sub_le _ _
    _ ≤ (1 - (ν : ℝ) / ((s : ℝ) + 1)) + (1 - (ν : ℝ) / ((s : ℝ) + 1)) := by
        rw [norm_mul, ha_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hrad_nn]
        linarith
    _ = 2 * ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) := by
        field_simp [hs1_pos.ne']
        ring

/-- **Exact Sharpness of the Multiplicity-`ν` Peripheral-Zero Bound**:
for every `1 ≤ ν ≤ s`, `p(X) = (X - 1)^ν * (X + 1)^(s + 1 - ν)` is a degree-`(s + 1)` unit-disk
polynomial divisible by `(X - 1)^ν` whose `s`-th derivative has its unique zero at
`(2 ν - s - 1) / (s + 1)`, attaining `minHigherDerivDist s p 1 = 2 * (s + 1 - ν) / (s + 1)`. -/
theorem meir_sharma_multiplicity_sharp {s ν : ℕ} (hν1 : 1 ≤ ν) (hνs : ν ≤ s) :
    let p : ℂ[X] := (X - 1) ^ ν * (X + 1) ^ (s + 1 - ν)
    IsUnitDiskPoly (s + 1) p ∧
      (X - C (1 : ℂ)) ^ ν ∣ p ∧
      minHigherDerivDist s p 1 = 2 * ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) := by
  intro p
  have h1_ne : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
  have h2_ne : (X + 1 : ℂ[X]) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℂ)
  have hp_ne : p ≠ 0 := mul_ne_zero (pow_ne_zero ν h1_ne) (pow_ne_zero (s + 1 - ν) h2_ne)
  have hp_deg : p.natDegree = s + 1 := by
    dsimp [p]
    rw [natDegree_mul (pow_ne_zero ν h1_ne) (pow_ne_zero (s + 1 - ν) h2_ne),
      natDegree_pow, natDegree_pow,
      show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C,
      show (X + 1 : ℂ[X]) = X - C (-1) by simp [sub_eq_add_neg], natDegree_X_sub_C]
    omega
  have hp_unit : IsUnitDiskPoly (s + 1) p := by
    refine ⟨hp_ne, hp_deg, ?_⟩
    intro z hz
    dsimp [p] at hz
    rw [IsRoot.def, eval_mul, eval_pow, eval_pow, eval_sub, eval_add, eval_X, eval_one,
      mul_eq_zero] at hz
    rcases hz with h1 | h2
    · have hz1 : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero_complex h1)
      simp [hz1]
    · have hzm1 : z = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero_complex h2)
      simp [hzm1]
  have hdvd : (X - C (1 : ℂ)) ^ ν ∣ p := ⟨(X + 1) ^ (s + 1 - ν), by simp [p]⟩
  refine ⟨hp_unit, hdvd, ?_⟩
  apply le_antisymm
  · exact meir_sharma_multiplicity_peripheral_dist_le hp_unit hν1 hνs (by omega)
      (by simp) hdvd
  · -- Compute p^{(s)} of degree 1 from its top two coefficients (s + 1 and s)
    have hps_deg : (higherDeriv s p).natDegree = 1 := by
      rw [natDegree_higherDeriv hp_ne (by omega), hp_deg]
      omega
    have hps_ne : higherDeriv s p ≠ 0 := higherDeriv_ne_zero hp_ne (by omega)
    -- Top coefficient p.coeff (s + 1) = 1 and next coefficient p.coeff s = s + 1 - 2 ν
    have hmon1 : ((X - 1 : ℂ[X]) ^ ν).Monic := (monic_X_sub_C (1 : ℂ)).pow ν
    have hmon2 : ((X + 1 : ℂ[X]) ^ (s + 1 - ν)).Monic := by
      rw [show (X + 1 : ℂ[X]) = X - C (-1) by simp [sub_eq_add_neg]]
      exact (monic_X_sub_C (-1 : ℂ)).pow (s + 1 - ν)
    have hmon_p : p.Monic := hmon1.mul hmon2
    have hps_c1 : (higherDeriv s p).coeff 1 = ((s + 1).factorial : ℂ) := by
      rw [coeff_higherDeriv, show 1 + s = s + 1 by omega]
      have hp_lead : p.coeff (s + 1) = 1 := by rw [← hp_deg]; exact hmon_p.leadingCoeff
      rw [hp_lead]
      simp
    -- Also compute p.nextCoeff using nextCoeff_mul
    have hdeg1 : ((X - 1 : ℂ[X]) ^ ν).natDegree = ν := by
      rw [natDegree_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
    have hdeg2 : ((X + 1 : ℂ[X]) ^ (s + 1 - ν)).natDegree = s + 1 - ν := by
      rw [natDegree_pow, show (X + 1 : ℂ[X]) = X - C (-1) by simp [sub_eq_add_neg],
        natDegree_X_sub_C, mul_one]
    have hnext_pow : ∀ (c : ℂ) (k : ℕ), ((X - C c) ^ (k + 1)).coeff k =
        -((k + 1 : ℕ) : ℂ) * c := by
      intro c k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, ih]
        have hmon : ((X - C c) ^ (k + 1)).Monic := (monic_X_sub_C c).pow (k + 1)
        have hlead : ((X - C c) ^ (k + 1)).coeff (k + 1) = 1 := by
          have hd : ((X - C c) ^ (k + 1)).natDegree = k + 1 := by
            rw [natDegree_pow, natDegree_X_sub_C, mul_one]
          have hlc : ((X - C c) ^ (k + 1)).coeff ((X - C c) ^ (k + 1)).natDegree = 1 :=
            hmon.leadingCoeff
          rwa [hd] at hlc
        rw [hlead]
        push_cast
        ring
    have hp_cs : p.coeff s = ((s : ℂ) + 1 - 2 * (ν : ℂ)) := by
      have hnext := hmon1.nextCoeff_mul hmon2
      change p.nextCoeff = _ at hnext
      rw [nextCoeff_of_natDegree_pos (by rw [hp_deg]; omega), hp_deg, Nat.add_sub_cancel] at hnext
      rw [nextCoeff_of_natDegree_pos (by rw [hdeg1]; omega), hdeg1] at hnext
      have hm2_pos : 0 < ((X + 1 : ℂ[X]) ^ (s + 1 - ν)).natDegree := by rw [hdeg2]; omega
      rw [nextCoeff_of_natDegree_pos hm2_pos, hdeg2] at hnext
      have hc1 : ((X - 1 : ℂ[X]) ^ ν).coeff (ν - 1) = -(ν : ℂ) := by
        have hν_eq : ν - 1 + 1 = ν := by omega
        have h := hnext_pow 1 (ν - 1)
        rw [hν_eq, show (X - C (1 : ℂ)) = X - 1 by simp, mul_one] at h
        exact h
      have hc2 : ((X + 1 : ℂ[X]) ^ (s + 1 - ν)).coeff (s + 1 - ν - 1) =
          (((s + 1 - ν : ℕ) : ℂ)) := by
        have hm_eq : s + 1 - ν - 1 + 1 = s + 1 - ν := by omega
        have h := hnext_pow (-1) (s + 1 - ν - 1)
        rw [hm_eq, show (X - C (-1 : ℂ)) = X + 1 by simp [sub_eq_add_neg]] at h
        rw [h]
        ring
      rw [hc1, hc2, Nat.cast_sub (by omega : ν ≤ s + 1), Nat.cast_add, Nat.cast_one] at hnext
      linear_combination hnext
    have hps_c0 :
        (higherDeriv s p).coeff 0 = (s.factorial : ℂ) * ((s : ℂ) + 1 - 2 * (ν : ℂ)) := by
      rw [coeff_higherDeriv, zero_add, hp_cs]
      simp
    -- Linear polynomial higherDeriv s p has unique root -coeff 0 / coeff 1
    have hset_ne :
        ({d : ℝ | ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖}).Nonempty := by
      obtain ⟨ζ, hζ⟩ := exists_root_higherDeriv (p := p) (s := s) (by rw [hp_deg]; omega)
      exact ⟨‖(1 : ℂ) - ζ‖, ζ, hζ, rfl⟩
    apply le_csInf hset_ne
    rintro _ ⟨ζ, hζ, rfl⟩
    have hlin_eq :
        higherDeriv s p =
          C ((higherDeriv s p).coeff 1) * X + C ((higherDeriv s p).coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ k =>
          have hk1 : 1 ≠ k + 1 + 1 := by omega
          have hk0 : k + 1 + 1 ≠ 0 := by omega
          rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_eq_right hk1, ite_eq_right hk0,
            mul_zero, add_zero]
          exact coeff_eq_zero_of_natDegree_lt (by rw [hps_deg]; omega)
    rw [IsRoot.def, hlin_eq, eval_add, eval_mul, eval_C, eval_X, eval_C, hps_c1, hps_c0] at hζ
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hs1c_ne : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast hs1_pos.ne'
    have hsf_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hfac_s1 : ((s + 1).factorial : ℂ) = ((s : ℂ) + 1) * (s.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac_s1] at hζ
    have hζ_val : ζ = (2 * (ν : ℂ) - (s : ℂ) - 1) / ((s : ℂ) + 1) := by
      have h0 : ((s : ℂ) + 1) * ζ + ((s : ℂ) + 1 - 2 * (ν : ℂ)) = 0 := by
        apply mul_left_cancel₀ hsf_ne
        linear_combination hζ
      apply (eq_div_iff hs1c_ne).mpr
      linear_combination h0
    have hdiff :
        (1 : ℂ) - ζ = (((2 * ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) : ℝ)) : ℂ) := by
      rw [hζ_val]
      push_cast
      field_simp [hs1c_ne]
      ring
    have hrhs_nn : 0 ≤ 2 * ((s : ℝ) + 1 - (ν : ℝ)) / ((s : ℝ) + 1) := by
      apply div_nonneg _ hs1_pos.le
      have : (ν : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hνs
      linarith
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hrhs_nn]

end TruthMines.HigherDerivativeSendovCodimensionTwo
