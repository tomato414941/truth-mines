module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Data.Finset.Sort

/-!
# Tschirnhaus power-completion, root-circle Liouville repulsion, and uniform squareclass collisions

Effective power-saving bounds for solutions `(n₁, n₂) ∈ [1, N]²` to bivariate squareclass collision
equations `m₂² f₁(n₁) = m₁² f₂(n₂)` across all parameters `1 ≤ m₁, m₂ ≤ Y` for separable integer
polynomials of degree `d ≥ 2`:

* **Tschirnhaus power-completion** (`tschirnhausShift`, `tschirnhausPoly`, `tschirnhausRem`):
  eliminates the degree-`(d - 1)` term over `ℤ[X]` while preserving nonvanishing of lower terms
  by `Separable.squarefree`.
* **Root-circle Liouville separation** (`liouville_root_circle`): uses Gauss's lemma on primitive
  binomials `m₂² X^d - m₁² ∈ ℤ[X]` and complex root-product telescoping on `|z| < 1` to prove an
  explicit `m₂`-uniform rational-approximation lower bound for `α = (m₁ / m₂)^{2 / d} ∉ ℚ`.
* **Uniform collision bounds** (`same_poly_diagonal_collisions_finite`,
  `two_poly_off_diagonal_collisions_le`): bounds off-diagonal collisions `(n₁, n₂) ∈ [1, N]²`
  uniformly by `C * (Y : ℝ)^4 * (N : ℝ)^(1 - 1 / (d : ℝ))` across all `1 ≤ m₁ < m₂ ≤ Y`.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical

namespace PolynomialQuadraticFields

/-! ## Integer Tschirnhaus power-completion -/

/-- Integer affine coordinate `u = d * a_d * x + a_{d-1}` eliminating the degree-`(d - 1)` term. -/
def tschirnhausShift (f : ℤ[X]) (x : ℤ) : ℤ :=
  (f.natDegree : ℤ) * f.leadingCoeff * x + f.coeff (f.natDegree - 1)

/-- Auxiliary rescaled polynomial `F₁(Y) = d^d a_d^{d-1} f(Y / (d a_d)) ∈ ℤ[Y]` for `deg f ≥ 2`. -/
def tschirnhausPrePoly (f : ℤ[X]) : ℤ[X] :=
  let d := f.natDegree
  let ad := f.leadingCoeff
  X ^ d + C ((d : ℤ) * f.coeff (d - 1)) * X ^ (d - 1) +
    ∑ j ∈ range (d - 1), C ((d : ℤ) ^ (d - j) * ad ^ (d - 1 - j) * f.coeff j) * X ^ j

/-- Depressed monic integer polynomial `g(U) = F₁(U - a_{d-1}) = U^d + R(U)` with zero `U^{d-1}`
coefficient and `g(d a_d x + a_{d-1}) = d^d a_d^{d-1} f(x)`. -/
def tschirnhausPoly (f : ℤ[X]) : ℤ[X] :=
  (tschirnhausPrePoly f).comp (X - C (f.coeff (f.natDegree - 1)))

/-- Lower-degree remainder `R(U) = g(U) - U^d` of `tschirnhausPoly f` (degree `≤ d - 2`). -/
def tschirnhausRem (f : ℤ[X]) : ℤ[X] :=
  tschirnhausPoly f - X ^ f.natDegree

lemma tschirnhausPoly_eq_add_rem (f : ℤ[X]) :
    tschirnhausPoly f = X ^ f.natDegree + tschirnhausRem f := by
  simp [tschirnhausRem]

private lemma eval_map_intCast {R : Type*} [CommRing R] (P : ℤ[X]) (z : ℤ) :
    (P.map (Int.castRingHom R)).eval (z : R) = ((P.eval z : ℤ) : R) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.map_monomial]

private lemma sum_comp {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (p : ι → R[X]) (q : R[X]) :
    (∑ j ∈ s, p j).comp q = ∑ j ∈ s, (p j).comp q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [sum_cons, add_comp, ih, sum_cons]

lemma tschirnhausPoly_eval (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (x : ℤ) :
    (tschirnhausPoly f).eval (tschirnhausShift f x) =
      (f.natDegree : ℤ) ^ f.natDegree * f.leadingCoeff ^ (f.natDegree - 1) * f.eval x := by
  set d := f.natDegree
  set ad := f.leadingCoeff
  set ad1 := f.coeff (d - 1)
  have hshift : tschirnhausShift f x - ad1 = (d : ℤ) * ad * x := by
    dsimp [tschirnhausShift, d, ad, ad1]; ring
  rw [tschirnhausPoly, eval_comp, eval_sub, eval_X, eval_C, hshift]
  dsimp [tschirnhausPrePoly, d, ad, ad1]
  rw [eval_add, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
  have hd1 : d - 1 + 1 = d := by omega
  have heval : f.eval x =
      ad * x ^ d + f.coeff (d - 1) * x ^ (d - 1) + ∑ j ∈ range (d - 1), f.coeff j * x ^ j := by
    rw [f.eval_eq_sum_range x, show d + 1 = (d - 1) + 1 + 1 by omega, sum_range_succ,
      sum_range_succ, hd1]
    dsimp [ad, d]
    ring
  rw [heval, mul_add, mul_add, mul_sum]
  congr 1
  · congr 1
    · have hpow : ad ^ d = ad ^ (d - 1) * ad := by
        rw [← pow_succ, hd1]
      calc ((d : ℤ) * ad * x) ^ d
          = (d : ℤ) ^ d * ad ^ d * x ^ d := by ring
        _ = (d : ℤ) ^ d * ad ^ (d - 1) * (ad * x ^ d) := by rw [hpow]; ring
    · have hpow_d : (d : ℤ) * (d : ℤ) ^ (d - 1) = (d : ℤ) ^ d := by
        rw [mul_comm, ← pow_succ, hd1]
      calc (d : ℤ) * f.coeff (d - 1) * ((d : ℤ) * ad * x) ^ (d - 1)
          = ((d : ℤ) * (d : ℤ) ^ (d - 1)) * ad ^ (d - 1) * (f.coeff (d - 1) * x ^ (d - 1)) := by
              ring
        _ = (d : ℤ) ^ d * ad ^ (d - 1) * (f.coeff (d - 1) * x ^ (d - 1)) := by rw [hpow_d]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have hdj : d - j + j = d := by omega
    have hadj : d - 1 - j + j = d - 1 := by omega
    calc (d : ℤ) ^ (d - j) * ad ^ (d - 1 - j) * f.coeff j * ((d : ℤ) * ad * x) ^ j
        = ((d : ℤ) ^ (d - j) * (d : ℤ) ^ j) * (ad ^ (d - 1 - j) * ad ^ j) * (f.coeff j * x ^ j) := by
            ring
      _ = (d : ℤ) ^ d * ad ^ (d - 1) * (f.coeff j * x ^ j) := by
            rw [← pow_add, ← pow_add, hdj, hadj]

lemma tschirnhausPoly_comp_rat (f : ℤ[X]) (hd : 2 ≤ f.natDegree) :
    ((tschirnhausPoly f).map (Int.castRingHom ℚ)).comp
        (C ((f.natDegree : ℚ) * (f.leadingCoeff : ℚ)) * X + C (f.coeff (f.natDegree - 1) : ℚ)) =
      C ((f.natDegree : ℚ) ^ f.natDegree * (f.leadingCoeff : ℚ) ^ (f.natDegree - 1)) *
        f.map (Int.castRingHom ℚ) := by
  set L := ((tschirnhausPoly f).map (Int.castRingHom ℚ)).comp
    (C ((f.natDegree : ℚ) * (f.leadingCoeff : ℚ)) * X + C (f.coeff (f.natDegree - 1) : ℚ))
  set R := C ((f.natDegree : ℚ) ^ f.natDegree * (f.leadingCoeff : ℚ) ^ (f.natDegree - 1)) *
    f.map (Int.castRingHom ℚ)
  by_contra hne
  have hsub : L - R ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ n : ℕ, (L - R).eval (n : ℚ) = 0 := by
    intro n
    rw [eval_sub, sub_eq_zero]
    dsimp [L, R]
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, eval_mul, eval_C]
    have hid := congrArg (Int.cast : ℤ → ℚ) (tschirnhausPoly_eval f hd (n : ℤ))
    have hshift_q : ((tschirnhausShift f (n : ℤ) : ℤ) : ℚ) =
        (f.natDegree : ℚ) * (f.leadingCoeff : ℚ) * (n : ℚ) + (f.coeff (f.natDegree - 1) : ℚ) := by
      dsimp [tschirnhausShift]; push_cast; ring
    have hn_q : (n : ℚ) = ((n : ℤ) : ℚ) := by simp
    rw [← hshift_q, eval_map_intCast, hn_q, eval_map_intCast]
    simpa using hid
  let S : Finset ℚ := (range ((L - R).natDegree + 1)).image (fun n : ℕ => (n : ℚ))
  have hcard : #S = (L - R).natDegree + 1 :=
    card_image_of_injective _ Nat.cast_injective |>.trans (card_range _)
  have hle : #S ≤ (L - R).natDegree := by
    refine (card_le_card (t := (L - R).roots.toFinset) ?_).trans
      ((L - R).roots.toFinset_card_le.trans (L - R).card_roots')
    intro q hq
    obtain ⟨n, _, rfl⟩ := mem_image.mp hq
    exact Multiset.mem_toFinset.mpr ((mem_roots hsub).mpr (hroots n))
  omega

lemma coeff_tschirnhausRem_eq_zero {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    {k : ℕ} (hk : f.natDegree - 1 ≤ k) :
    (tschirnhausRem f).coeff k = 0 := by
  set d := f.natDegree
  set ad := f.leadingCoeff
  set ad1 := f.coeff (d - 1)
  have hlow : ((∑ j ∈ range (d - 1),
      C ((d : ℤ) ^ (d - j) * ad ^ (d - 1 - j) * f.coeff j) * X ^ j).comp (X - C ad1)).coeff k = 0 := by
    rw [sum_comp, finsetSum_coeff]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    apply coeff_eq_zero_of_natDegree_lt
    rw [mul_comp, C_comp, pow_comp, X_comp]
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    refine (natDegree_pow_le.trans ?_).trans_lt (show j * 1 < k by omega)
    gcongr
    rw [sub_eq_add_neg, ← map_neg]
    exact (natDegree_X_add_C (-ad1)).le
  rw [tschirnhausRem, coeff_sub, tschirnhausPoly, tschirnhausPrePoly, add_comp, add_comp]
  change (((X ^ d : ℤ[X]).comp (X - C ad1) +
      (C ((d : ℤ) * ad1) * X ^ (d - 1)).comp (X - C ad1) + _).coeff k) -
      (X ^ d : ℤ[X]).coeff k = 0
  rw [coeff_add, hlow, add_zero, coeff_add, pow_comp, mul_comp, C_comp, pow_comp, X_comp,
    sub_eq_add_neg (X : ℤ[X]), ← map_neg C ad1, coeff_C_mul, coeff_X_add_C_pow, coeff_X_add_C_pow,
    coeff_X_pow]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hkd1 : k = d - 1 := by omega
    subst hkd1
    have hd_ne : ¬ (d - 1 = d) := by omega
    have hsub1 : d - (d - 1) = 1 := by omega
    rw [ite_eq_right hd_ne, sub_zero, hsub1, Nat.sub_self, pow_one, pow_zero, one_mul,
      Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1),
      Nat.choose_one_right]
    ring
  · have hgt1 : d - 1 < d := by omega
    rw [ite_eq_left rfl, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
      Nat.choose_eq_zero_of_lt hgt1, Nat.cast_zero, mul_zero, mul_zero, add_zero, sub_self]
  · have hne : ¬ (k = d) := by omega
    have hgt1 : d - 1 < k := by omega
    rw [ite_eq_right hne, Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt hgt1]
    simp

lemma tschirnhausRem_eval_real {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (u : ℝ) :
    ((tschirnhausRem f).map (Int.castRingHom ℝ)).eval u =
      ∑ k ∈ range (f.natDegree - 1), ((tschirnhausRem f).coeff k : ℝ) * u ^ k := by
  set R := (tschirnhausRem f).map (Int.castRingHom ℝ)
  have hev : R.eval u =
      ∑ k ∈ range (max (R.natDegree + 1) (f.natDegree - 1)), R.coeff k * u ^ k :=
    eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) u
  rw [hev]
  have hcongr_R : ∑ k ∈ range (f.natDegree - 1), ((tschirnhausRem f).coeff k : ℝ) * u ^ k =
      ∑ k ∈ range (f.natDegree - 1), R.coeff k * u ^ k := by
    simp [R, coeff_map]
  rw [hcongr_R]
  symm
  apply sum_subset (range_mono (le_max_right _ _))
  intro k hk hnot
  rw [mem_range, not_lt] at hnot
  have hz : (tschirnhausRem f).coeff k = 0 := coeff_tschirnhausRem_eq_zero hd hnot
  simp [R, coeff_map, hz]

lemma tschirnhausPoly_eval_real (f : ℤ[X]) (u : ℝ) :
    ((tschirnhausPoly f).map (Int.castRingHom ℝ)).eval u =
      u ^ f.natDegree + ((tschirnhausRem f).map (Int.castRingHom ℝ)).eval u := by
  conv_lhs => rw [tschirnhausPoly_eq_add_rem f]
  simp [Polynomial.map_add, eval_add, eval_pow, eval_X]

lemma exists_coeff_tschirnhausRem_ne_zero {f : ℤ[X]}
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) (hd : 2 ≤ f.natDegree) :
    ∃ k < f.natDegree - 1, (tschirnhausRem f).coeff k ≠ 0 := by
  by_contra! hall
  have hrem0 : tschirnhausRem f = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < f.natDegree - 1
    · exact hall k hk
    · exact coeff_tschirnhausRem_eq_zero hd (not_lt.mp hk)
  have hpoly : tschirnhausPoly f = X ^ f.natDegree := by
    rw [tschirnhausPoly_eq_add_rem, hrem0, add_zero]
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hd
  set d := f.natDegree
  set ad := f.leadingCoeff
  set ad1 := f.coeff (d - 1)
  have had0 : (ad : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdad0 : (d : ℚ) * (ad : ℚ) ≠ 0 := mul_ne_zero hd0 had0
  have hcomp := tschirnhausPoly_comp_rat f hd
  rw [hpoly, Polynomial.map_pow, map_X, pow_comp, X_comp] at hcomp
  set r : ℚ := (ad1 : ℚ) / ((d : ℚ) * (ad : ℚ))
  have hlin : C ((d : ℚ) * (ad : ℚ)) * X + C (ad1 : ℚ) =
      C ((d : ℚ) * (ad : ℚ)) * (X + C r) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ hdad0]
  rw [hlin, mul_pow, ← C_pow] at hcomp
  have hconst_ne : ((d : ℚ) ^ d * (ad : ℚ) ^ (d - 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hd0) (pow_ne_zero _ had0)
  have hf_eq : f.map (algebraMap ℤ ℚ) = C (ad : ℚ) * (X + C r) ^ d := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hconst_ne)
    have hmap : f.map (algebraMap ℤ ℚ) = f.map (Int.castRingHom ℚ) := rfl
    rw [hmap, ← hcomp, ← mul_assoc, ← C_mul]
    congr 2
    have hpow_ad : (ad : ℚ) ^ (d - 1) * (ad : ℚ) = (ad : ℚ) ^ d := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    calc ((d : ℚ) * (ad : ℚ)) ^ d
        = (d : ℚ) ^ d * ((ad : ℚ) ^ (d - 1) * (ad : ℚ)) := by rw [hpow_ad]; ring
      _ = (d : ℚ) ^ d * (ad : ℚ) ^ (d - 1) * (ad : ℚ) := by ring
  have hdvd : (X + C r) * (X + C r) ∣ f.map (algebraMap ℤ ℚ) := by
    rw [hf_eq, show d = 2 + (d - 2) by omega, pow_add, sq]
    exact ⟨C (ad : ℚ) * (X + C r) ^ (d - 2), by ring⟩
  have hunit : IsUnit (X + C r) := hsep.squarefree (X + C r) hdvd
  have hdeg0 := natDegree_eq_zero_of_isUnit hunit
  rw [natDegree_X_add_C] at hdeg0
  omega

/-! ## Root-circle Liouville separation on `m₂² X^d - m₁²` -/

private lemma multiset_prod_norm_le (s : Multiset ℂ) (y : ℂ)
    (hs : ∀ z ∈ s, ‖y - z‖ ≤ 3) :
    ‖(s.map fun z => y - z).prod‖ ≤ (3 : ℝ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b t iht =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (hs b (Multiset.mem_cons_self b t))
      (iht fun z hz => hs z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) (by norm_num)

private lemma multiset_prod_lipschitz :
    ∀ (M : Multiset ℂ) {x y : ℂ},
      (∀ z ∈ M, ‖x - z‖ ≤ 3 ∧ ‖y - z‖ ≤ 3) →
      ‖(M.map fun z => x - z).prod - (M.map fun z => y - z).prod‖ ≤
        (Multiset.card M : ℝ) * (3 : ℝ) ^ (Multiset.card M - 1) * ‖x - y‖ := by
  intro M
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    intro x y hb
    have ha := hb a (Multiset.mem_cons_self a s)
    have hs : ∀ z ∈ s, ‖x - z‖ ≤ 3 ∧ ‖y - z‖ ≤ 3 :=
      fun z hz => hb z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel]
    set Px := (s.map fun z => x - z).prod
    set Py := (s.map fun z => y - z).prod
    have hPy_norm : ‖Py‖ ≤ (3 : ℝ) ^ Multiset.card s :=
      multiset_prod_norm_le s y fun z hz => (hs z hz).2
    have hsplit : (x - a) * Px - (y - a) * Py = (x - y) * Py + (x - a) * (Px - Py) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖x - y‖ * ‖Py‖ ≤ (3 : ℝ) ^ Multiset.card s * ‖x - y‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hPy_norm (norm_nonneg _)
    by_cases hcard : Multiset.card s = 0
    · obtain rfl := Multiset.card_eq_zero.mp hcard
      dsimp [Px, Py] at h1 ⊢
      simp at h1 ⊢
    · have hpow : (3 : ℝ) * (3 : ℝ) ^ (Multiset.card s - 1) = (3 : ℝ) ^ Multiset.card s := by
        rw [← pow_succ', show Multiset.card s - 1 + 1 = Multiset.card s by omega]
      have h2 : ‖x - a‖ * ‖Px - Py‖ ≤
          (Multiset.card s : ℝ) * (3 : ℝ) ^ Multiset.card s * ‖x - y‖ := by
        calc ‖x - a‖ * ‖Px - Py‖
            ≤ 3 * ((Multiset.card s : ℝ) * (3 : ℝ) ^ (Multiset.card s - 1) * ‖x - y‖) :=
              mul_le_mul ha.1 (ih hs) (norm_nonneg _) (by norm_num)
          _ = (Multiset.card s : ℝ) * ((3 : ℝ) * (3 : ℝ) ^ (Multiset.card s - 1)) * ‖x - y‖ := by ring
          _ = (Multiset.card s : ℝ) * (3 : ℝ) ^ Multiset.card s * ‖x - y‖ := by rw [hpow]
      push_cast
      linarith

private lemma exists_irreducible_dvd_eval_zero {W : ℤ[X]} (hW0 : W ≠ 0)
    {α : ℝ} (hroot : (W.map (Int.castRingHom ℝ)).eval α = 0) :
    ∃ P : ℤ[X], Irreducible P ∧ P ∣ W ∧ (P.map (Int.castRingHom ℝ)).eval α = 0 := by
  induction W using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hW0 rfl).elim
  | unit u hu =>
    exfalso
    have hu' : IsUnit ((u.map (Int.castRingHom ℝ)).eval α) :=
      (hu.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map (evalRingHom α)
    exact hu'.ne_zero hroot
  | mul z p hz hp ih =>
    rw [Polynomial.map_mul, eval_mul] at hroot
    rcases mul_eq_zero.mp hroot with hp0 | hz0
    · exact ⟨p, hp, dvd_mul_right p z, hp0⟩
    · obtain ⟨P, hP, hdvd, hP0⟩ := ih hz hz0
      exact ⟨P, hP, hdvd.trans (dvd_mul_left z p), hP0⟩

/-- **Root-circle Liouville separation**:
For `d ≥ 2`, coprime `1 ≤ m₁ < m₂`, and `α = (m₁ / m₂)^{2 / d}`, if `α` is irrational then for
every integer `a` and positive integer `b`,
`|(a : ℝ) - α * (b : ℝ)| ≥ 1 / (d * 3^d * m₂² * b^{d - 1})`. -/
lemma liouville_root_circle {d m₁ m₂ : ℕ} (hd : 2 ≤ d)
    (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) (hcop : m₁.Coprime m₂)
    (hirr : ¬ ∃ q : ℚ, (q : ℝ) = (((m₁ : ℝ) / (m₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ)))) :
    ∀ (a : ℤ) (b : ℕ), 1 ≤ b →
      1 / ((d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (d - 1)) ≤
        |(a : ℝ) - (((m₁ : ℝ) / (m₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ))) * (b : ℝ)| := by
  set α : ℝ := ((m₁ : ℝ) / (m₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ))
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hfrac_pos : 0 < (m₁ : ℝ) / (m₂ : ℝ) := div_pos hm₁_pos hm₂_pos
  have hfrac_lt : (m₁ : ℝ) / (m₂ : ℝ) < 1 := (div_lt_one hm₂_pos).mpr (by exact_mod_cast hm)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hfrac_pos _
  have hα_lt : α < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (div_pos two_pos hd_pos)
  have hα_pow : α ^ d = (m₁ : ℝ) ^ 2 / (m₂ : ℝ) ^ 2 := by
    dsimp [α]
    rw [← Real.rpow_mul_natCast hfrac_pos.le, div_mul_cancel₀ _ hd_pos.ne',
      Real.rpow_ofNat, div_pow]
  let W : ℤ[X] := C ((m₂ : ℤ) ^ 2) * X ^ d - C ((m₁ : ℤ) ^ 2)
  have hd0 : d ≠ 0 := by omega
  have hW_coeff_d : W.coeff d = (m₂ : ℤ) ^ 2 := by
    dsimp [W]
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    simp [hd0]
  have hW_coeff_0 : W.coeff 0 = -((m₁ : ℤ) ^ 2) := by
    dsimp [W]
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    simp [Ne.symm hd0]
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hW_coeff_d
    have : (m₂ : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact this hW_coeff_d.symm
  have hW_deg : W.natDegree = d := by
    apply le_antisymm
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · simp
    · exact le_natDegree_of_ne_zero (by
        rw [hW_coeff_d]
        exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  have hW_prim : W.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hdvd_d : r ∣ (m₂ : ℤ) ^ 2 := by
      rw [← hW_coeff_d]
      obtain ⟨Q, hQ⟩ := hr
      rw [hQ, coeff_C_mul]
      exact dvd_mul_right r _
    have hdvd_0 : r ∣ (m₁ : ℤ) ^ 2 := by
      have hneg : r ∣ W.coeff 0 := by
        obtain ⟨Q, hQ⟩ := hr
        rw [hQ, coeff_C_mul]
        exact dvd_mul_right r _
      rw [hW_coeff_0, dvd_neg] at hneg
      exact hneg
    have hnat_d : r.natAbs ∣ m₂ ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_d
      simpa [Int.natAbs_pow] using this
    have hnat_0 : r.natAbs ∣ m₁ ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_0
      simpa [Int.natAbs_pow] using this
    have hu : r.natAbs = 1 :=
      Nat.eq_one_of_dvd_coprimes (hcop.pow 2 2) hnat_0 hnat_d
    exact Int.isUnit_iff_natAbs_eq.mpr hu
  have hW_root : (W.map (Int.castRingHom ℝ)).eval α = 0 := by
    dsimp [W]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_C]
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, hα_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hm₂_pos.ne'), sub_self]
  obtain ⟨P, hP_irr, hP_dvd, hP_root⟩ := exists_irreducible_dvd_eval_zero hW0 hW_root
  have hP0 : P ≠ 0 := hP_irr.ne_zero
  have hP_prim : P.IsPrimitive := isPrimitive_of_dvd hW_prim hP_dvd
  have hPQ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mp hP_irr
  set e := P.natDegree
  have he_le : e ≤ d := by
    rw [← hW_deg]
    exact natDegree_le_of_dvd hP_dvd hW0
  have he_ge2 : 2 ≤ e := by
    by_contra! hlt
    have hcases : P.natDegree = 0 ∨ P.natDegree = 1 := by omega
    rcases hcases with hdeg0 | hdeg1
    · have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      rw [hC] at hP0 hP_root
      rw [Polynomial.map_C, eval_C, eq_intCast] at hP_root
      have hc0 : P.coeff 0 = 0 := by exact_mod_cast hP_root
      exact hP0 (by simp [hc0])
    · have hlin : P = C (P.coeff 1) * X + C (P.coeff 0) := eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hc1 : P.coeff 1 ≠ 0 := by
        rw [← hdeg1]
        exact leadingCoeff_ne_zero.mpr hP0
      rw [hlin, eval_map, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C] at hP_root
      simp only [eq_intCast] at hP_root
      have hc1_r : (P.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1
      apply hirr
      refine ⟨-(P.coeff 0 : ℚ) / (P.coeff 1 : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hc1_r]
      linarith
  have hP_lead_le : |(P.leadingCoeff : ℝ)| ≤ (m₂ : ℝ) ^ 2 := by
    obtain ⟨Q, hQ⟩ := hP_dvd
    have hlead : W.leadingCoeff = P.leadingCoeff * Q.leadingCoeff := by
      rw [hQ, leadingCoeff_mul]
    have hW_lc : W.leadingCoeff = (m₂ : ℤ) ^ 2 := by
      rw [leadingCoeff, hW_deg, hW_coeff_d]
    have hdvd_lc : P.leadingCoeff.natAbs ∣ m₂ ^ 2 := by
      have := congrArg Int.natAbs (hW_lc.symm.trans hlead)
      simp only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at this
      exact ⟨Q.leadingCoeff.natAbs, this⟩
    have hnat_le : P.leadingCoeff.natAbs ≤ m₂ ^ 2 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))) hdvd_lc
    have habs : |(P.leadingCoeff : ℝ)| = (P.leadingCoeff.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs, ← Nat.cast_pow]
    exact_mod_cast hnat_le
  -- No rational roots of `P`
  have hno_rat_root : ∀ q : ℚ, (P.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
    intro q hq
    have hdvd_q : X - C q ∣ P.map (Int.castRingHom ℚ) := dvd_iff_isRoot.mpr hq
    obtain ⟨R, hR⟩ := hdvd_q
    have hPQ0 : P.map (Int.castRingHom ℚ) ≠ 0 :=
      Polynomial.map_ne_zero_iff (Int.cast_injective) |>.mpr hP0
    have hR0 : R ≠ 0 := fun h0 => hPQ0 (by simp [hR, h0])
    have hdeg_PQ : (P.map (Int.castRingHom ℚ)).natDegree = e :=
      natDegree_map_eq_of_injective Int.cast_injective P
    have hdeg_R : 1 ≤ R.natDegree := by
      have hmul_deg : (P.map (Int.castRingHom ℚ)).natDegree = (X - C q).natDegree + R.natDegree := by
        rw [hR, natDegree_mul (X_sub_C_ne_zero q) hR0]
      rw [hdeg_PQ, natDegree_X_sub_C] at hmul_deg
      omega
    rcases hPQ_irr.isUnit_or_isUnit hR with hu1 | hu2
    · have := natDegree_eq_zero_of_isUnit hu1
      rw [natDegree_X_sub_C] at this
      omega
    · have := natDegree_eq_zero_of_isUnit hu2
      omega
  -- Complex root-product Lipschitz bound on `[-2, 2]`
  set Pℂ : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPℂ_deg : Pℂ.natDegree = e := natDegree_map_eq_of_injective Int.cast_injective P
  have hPℂ_lc : Pℂ.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [leadingCoeff, hPℂ_deg, coeff_map, eq_intCast]; rfl
  have hPℂ0 : Pℂ ≠ 0 := Polynomial.map_ne_zero_iff Int.cast_injective |>.mpr hP0
  have hsp : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hcard_roots : Multiset.card Pℂ.roots = e := by
    have := hsp.natDegree_eq_card_roots
    omega
  have hroots_lt1 : ∀ z ∈ Pℂ.roots, ‖z‖ < 1 := by
    intro z hz
    have hroot_P : Pℂ.eval z = 0 := (mem_roots hPℂ0).mp hz
    obtain ⟨Q, hQ⟩ := hP_dvd
    have hWℂ_root : (W.map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [hQ, Polynomial.map_mul, eval_mul, show P.map (Int.castRingHom ℂ) = Pℂ from rfl,
        hroot_P, zero_mul]
    dsimp [W] at hWℂ_root
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
      eval_C] at hWℂ_root
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at hWℂ_root
    have hzeq : ((m₂ : ℂ) ^ 2) * z ^ d = (m₁ : ℂ) ^ 2 := sub_eq_zero.mp hWℂ_root
    have hnorm := congrArg norm hzeq
    simp only [norm_mul, norm_pow, Complex.norm_natCast] at hnorm
    have hzd : ‖z‖ ^ d = (m₁ : ℝ) ^ 2 / (m₂ : ℝ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hm₂_pos.ne')]
      linarith
    have hzd_lt : ‖z‖ ^ d < 1 ^ d := by
      rw [hzd, one_pow]
      exact (div_lt_one (pow_pos hm₂_pos 2)).mpr
        (pow_lt_pow_left₀ (by exact_mod_cast hm) hm₁_pos.le (by decide))
    by_contra! hge1
    exact (not_le_of_gt hzd_lt) (pow_le_pow_left₀ zero_le_one hge1 d)
  -- Main bound for arbitrary `a : ℤ`, `b ≥ 1`
  intro a b hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hden_pos : 0 < (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (d - 1) := by positivity
  set x : ℝ := (a : ℝ) / (b : ℝ)
  by_cases hx2 : 2 < |x|
  · -- Far from `α ∈ (0, 1)`: `|a - α b| = b |x - α| ≥ b (|x| - α) ≥ b ≥ 1 ≥ 1 / (...)`
    have hdiff_ge1 : 1 ≤ |x - α| := by
      have htri := abs_sub_abs_le_abs_sub x α
      rw [abs_of_pos hα_pos] at htri
      linarith
    have hab_ge1 : 1 ≤ |(a : ℝ) - α * (b : ℝ)| := by
      have hrew : (a : ℝ) - α * (b : ℝ) = (x - α) * (b : ℝ) := by
        dsimp [x]; field_simp [hb_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hb_pos]
      nlinarith
    have hden_ge1 : 1 ≤ (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (d - 1) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ (m₂ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m₂))
      have h4 : (1 : ℝ) ≤ (b : ℝ) ^ (d - 1) := one_le_pow₀ hb_ge1
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (d - 1) := by gcongr
    exact ((div_le_one hden_pos).mpr hden_ge1).trans hab_ge1
  · push Not at hx2
    -- Integer clearing lower bound `1 / b^e ≤ |P_ℝ(x)|`
    let q : ℚ := (a : ℚ) / (b : ℚ)
    let N_int : ℤ := ∑ j ∈ range (e + 1), P.coeff j * a ^ j * (b : ℤ) ^ (e - j)
    have hN_rat : (N_int : ℚ) = (b : ℚ) ^ e * (P.map (Int.castRingHom ℚ)).eval q := by
      have hev_q : (P.map (Int.castRingHom ℚ)).eval q =
          ∑ j ∈ range (e + 1), (P.map (Int.castRingHom ℚ)).coeff j * q ^ j :=
        eval_eq_sum_range' (by rw [natDegree_map_eq_of_injective Int.cast_injective]; exact lt_add_one e) q
      rw [hev_q, mul_sum]
      push_cast [N_int]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [coeff_map, eq_intCast]
      have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hej : (e - j) + j = e := by omega
      have hpow_b : (b : ℚ) ^ e = (b : ℚ) ^ (e - j) * (b : ℚ) ^ j := by
        rw [← pow_add, hej]
      dsimp [q]
      rw [div_pow, hpow_b]
      field_simp [hb_q]
    have hN_ne0 : N_int ≠ 0 := by
      intro h0
      have hrat0 : (b : ℚ) ^ e * (P.map (Int.castRingHom ℚ)).eval q = 0 := by
        rw [← hN_rat, h0, Int.cast_zero]
      rcases mul_eq_zero.mp hrat0 with hb0 | hq0
      · exact (pow_ne_zero e (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))) hb0
      · exact hno_rat_root q hq0
    have hN_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
      have habs : (1 : ℕ) ≤ N_int.natAbs := Int.natAbs_pos.mpr hN_ne0
      have hcast : |(N_int : ℝ)| = (N_int.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hcast]
      exact_mod_cast habs
    have hP_real_eq : |(N_int : ℝ)| = (b : ℝ) ^ e * |(P.map (Int.castRingHom ℝ)).eval x| := by
      have hreal : (N_int : ℝ) = (b : ℝ) ^ e * (P.map (Int.castRingHom ℝ)).eval x := by
        have := congrArg (Rat.cast : ℚ → ℝ) hN_rat
        push_cast at this
        rw [this]
        congr 1
        rw [eval_map, eval_map, P.eval₂_eq_sum_range, P.eval₂_eq_sum_range]
        push_cast
        simp [q, x]
      rw [hreal, abs_mul, abs_of_pos (pow_pos hb_pos e)]
    -- Lipschitz upper bound `|P_ℝ(x)| ≤ m₂² * d * 3^d * |x - α|`
    have hlip : |(P.map (Int.castRingHom ℝ)).eval x| ≤
        (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * |x - α| := by
      have hx_c : Complex.ofReal ((P.map (Int.castRingHom ℝ)).eval x) = Pℂ.eval (x : ℂ) := by
        rw [eval_map, eval_map, P.eval₂_eq_sum_range, P.eval₂_eq_sum_range]
        push_cast; simp
      have hα_c : Complex.ofReal ((P.map (Int.castRingHom ℝ)).eval α) = Pℂ.eval (α : ℂ) := by
        rw [eval_map, eval_map, P.eval₂_eq_sum_range, P.eval₂_eq_sum_range]
        push_cast; simp
      have hnorm_eq : |(P.map (Int.castRingHom ℝ)).eval x| = ‖Pℂ.eval (x : ℂ) - Pℂ.eval (α : ℂ)‖ := by
        rw [← hα_c, hP_root, Complex.ofReal_zero, sub_zero, ← hx_c, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hnorm_eq, hsp.eval_eq_prod_roots (x : ℂ), hsp.eval_eq_prod_roots (α : ℂ), ← mul_sub,
        norm_mul, hPℂ_lc]
      have hlc_norm : ‖(P.leadingCoeff : ℂ)‖ = |(P.leadingCoeff : ℝ)| := by simp
      rw [hlc_norm]
      have hprod_lip := multiset_prod_lipschitz Pℂ.roots (x := (x : ℂ)) (y := (α : ℂ)) fun z hz => by
        have hz1 := (hroots_lt1 z hz).le
        have hxz : ‖(x : ℂ) - z‖ ≤ 3 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith
        have hαz : ‖(α : ℂ) - z‖ ≤ 3 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
          linarith
        exact ⟨hxz, hαz⟩
      have hxy_norm : ‖(x : ℂ) - (α : ℂ)‖ = |x - α| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hcard_roots, hxy_norm] at hprod_lip
      have he_d : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast he_le
      have h3_le : (3 : ℝ) ^ (e - 1) ≤ (3 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc |(P.leadingCoeff : ℝ)| *
              ‖(Pℂ.roots.map fun z => (x : ℂ) - z).prod - (Pℂ.roots.map fun z => (α : ℂ) - z).prod‖
          ≤ (m₂ : ℝ) ^ 2 * ((e : ℝ) * (3 : ℝ) ^ (e - 1) * |x - α|) :=
            mul_le_mul hP_lead_le hprod_lip (norm_nonneg _) (by positivity)
        _ ≤ (m₂ : ℝ) ^ 2 * ((d : ℝ) * (3 : ℝ) ^ d * |x - α|) := by
            gcongr
        _ = (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * |x - α| := by ring
    -- Combine `1 ≤ b^e |P_ℝ(x)|` with `b |x - α| = |a - α b|` and `b^{e - 1} ≤ b^{d - 1}`
    have hbe_split : (b : ℝ) ^ e = (b : ℝ) ^ (e - 1) * (b : ℝ) := by
      rw [← pow_succ, show e - 1 + 1 = e by omega]
    have hbx : (b : ℝ) * |x - α| = |(a : ℝ) - α * (b : ℝ)| := by
      have hrew : (a : ℝ) - α * (b : ℝ) = (b : ℝ) * (x - α) := by
        dsimp [x]; field_simp [hb_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hb_pos]
    have hpow_le : (b : ℝ) ^ (e - 1) ≤ (b : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ hb_ge1 (by omega)
    rw [div_le_iff₀ hden_pos]
    calc (1 : ℝ)
        ≤ |(N_int : ℝ)| := hN_ge1
      _ = (b : ℝ) ^ e * |(P.map (Int.castRingHom ℝ)).eval x| := hP_real_eq
      _ ≤ ((b : ℝ) ^ (e - 1) * (b : ℝ)) * ((d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * |x - α|) := by
          rw [← hbe_split]
          exact mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (e - 1) * ((b : ℝ) * |x - α|) := by ring
      _ = (d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (e - 1) * |(a : ℝ) - α * (b : ℝ)| := by
          rw [hbx]
      _ ≤ |(a : ℝ) - α * (b : ℝ)| * ((d : ℝ) * (3 : ℝ) ^ d * (m₂ : ℝ) ^ 2 * (b : ℝ) ^ (d - 1)) := by
          rw [mul_comm |(a : ℝ) - _|]
          exact mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)

/-! ## Pairwise gap counting, diagonal finiteness, and `Y`-uniform off-diagonal bounds -/

private lemma card_le_of_pairwise_gap {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → Δ ≤ (y : ℝ) - (x : ℝ)) :
    (#S : ℝ) ≤ (N : ℝ) / Δ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  set k := #S
  have hk : 1 ≤ k := card_pos.mpr hne
  let emb := S.orderEmbOfFin rfl
  let g : ℕ → ℝ := fun j =>
    if h : j < k then (emb ⟨j, h⟩ : ℝ) else (emb ⟨k - 1, by omega⟩ : ℝ)
  have hstep : ∀ i ∈ range (k - 1), Δ ≤ g (i + 1) - g i := by
    intro i hi
    rw [mem_range] at hi
    have h1 : i + 1 < k := by omega
    have h0 : i < k := by omega
    simp only [g, h1, h0, ↓reduceDIte]
    exact hgap (emb ⟨i, h0⟩) (orderEmbOfFin_mem S rfl _)
      (emb ⟨i + 1, h1⟩) (orderEmbOfFin_mem S rfl _) (emb.strictMono (Nat.lt_succ_self i))
  have hsum : ((k - 1 : ℕ) : ℝ) * Δ ≤
      (emb ⟨k - 1, by omega⟩ : ℝ) - (emb ⟨0, by omega⟩ : ℝ) := by
    have hconst : ((k - 1 : ℕ) : ℝ) * Δ = ∑ _i ∈ range (k - 1), Δ := by
      simp [nsmul_eq_mul]
    rw [hconst]
    refine (sum_le_sum hstep).trans ?_
    rw [sum_range_sub g (k - 1)]
    have hk1 : k - 1 < k := by omega
    have h0 : 0 < k := by omega
    simp [g, hk1, h0]
  have hmax : (emb ⟨k - 1, by omega⟩ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (mem_Icc.mp (hS (orderEmbOfFin_mem S rfl _))).2
  have hmin : (1 : ℝ) ≤ (emb ⟨0, by omega⟩ : ℝ) := by
    exact_mod_cast (mem_Icc.mp (hS (orderEmbOfFin_mem S rfl _))).1
  have hk_div : ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  linarith

private lemma pow_sub_pow_ge {d : ℕ} (hd : 1 ≤ d) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |A - B| * B ^ (d - 1) ≤ |A ^ d - B ^ d| := by
  have hid : A ^ d - B ^ d = (A - B) * ∑ j ∈ range d, A ^ j * B ^ (d - 1 - j) := by
    clear hd hA hB
    induction d with
    | zero => simp
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp only [Nat.add_sub_cancel]
        rw [sum_range_succ, Nat.sub_self m, pow_zero, mul_one, mul_add]
        have hstep : (A - B) * ∑ x ∈ range m, A ^ x * B ^ (m - x) =
            B * ((A - B) * ∑ x ∈ range m, A ^ x * B ^ (m - 1 - x)) := by
          rw [mul_sum, ← mul_assoc, mul_comm B (A - B), mul_assoc, mul_sum, mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [mem_range] at hj
          have hsub : m - j = (m - 1 - j) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hstep, ← ih]
        ring
  have hsum_pos : B ^ (d - 1) ≤ ∑ j ∈ range d, A ^ j * B ^ (d - 1 - j) := by
    have h0_mem : 0 ∈ range d := mem_range.mpr (by omega)
    calc B ^ (d - 1)
        = A ^ 0 * B ^ (d - 1 - 0) := by simp
      _ ≤ ∑ j ∈ range d, A ^ j * B ^ (d - 1 - j) :=
          single_le_sum (f := fun j => A ^ j * B ^ (d - 1 - j)) (fun j _ => by positivity) h0_mem
  rw [hid, abs_mul, abs_of_nonneg (le_trans (by positivity) hsum_pos)]
  exact mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)

private lemma poly_fiber_card_le_of_pos_deg {f : ℤ[X]} (hd : 1 ≤ f.natDegree) (v : ℤ) (N : ℕ) :
    #((Icc 1 N).filter fun n : ℕ => f.eval (n : ℤ) = v) ≤ f.natDegree := by
  have hf0 : f ≠ 0 := by intro h0; simp [h0] at hd
  set G : ℤ[X] := f - C v
  have hG_deg : G.natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega)
  have hG0 : G ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hG_deg; omega
  rw [← hG_deg]
  refine (card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
    (t := G.roots.toFinset) ?_ fun _ _ _ _ h => Int.ofNat_inj.mp h).trans
    (G.roots.toFinset_card_le.trans G.card_roots')
  intro n hn
  rw [mem_coe] at hn ⊢
  obtain ⟨_, hev⟩ := mem_filter.mp hn
  rw [Multiset.mem_toFinset, mem_roots hG0, IsRoot]
  simp [G, hev]

/-- **Diagonal collision finiteness (`m₁ = m₂`)**:
For any polynomial `f ∈ ℤ[X]` with `deg f ≥ 1`, there are only boundedly many off-diagonal equal-value
pairs `(n₁, n₂) ∈ [1, N]²` (`n₁ ≠ n₂`) satisfying `f(n₁) = f(n₂)`, uniformly in `N`. -/
theorem same_poly_diagonal_collisions_finite {f : ℤ[X]} (hd : 1 ≤ f.natDegree) :
    ∃ K : ℕ, ∀ N : ℕ,
      #(((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        p.1 ≠ p.2 ∧ f.eval (p.1 : ℤ) = f.eval (p.2 : ℤ)) ≤ K := by
  -- Reduce to `f.leadingCoeff > 0` by replacing `f` with `-f` if needed
  wlog had : 0 < f.leadingCoeff generalizing f
  · have hf0 : f ≠ 0 := by intro h0; simp [h0] at hd
    have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have had_neg : 0 < (-f).leadingCoeff := by
      rw [leadingCoeff_neg]
      omega
    have hd_neg : 1 ≤ (-f).natDegree := by rwa [natDegree_neg]
    obtain ⟨K, hK⟩ := this hd_neg had_neg
    refine ⟨K, fun N => ?_⟩
    convert hK N using 2
    ext ⟨n₁, n₂⟩
    simp [eval_neg]
  set d := f.natDegree
  have hf_real : ∀ n : ℕ, ((f.eval (n : ℤ) : ℤ) : ℝ) =
      (f.leadingCoeff : ℝ) * (n : ℝ) ^ d +
        ∑ j ∈ range d, (f.coeff j : ℝ) * (n : ℝ) ^ j := by
    intro n
    have := congrArg (Int.cast : ℤ → ℝ) (f.eval_eq_sum_range (n : ℤ))
    push_cast at this
    rw [this, sum_range_succ, add_comm]
    rfl
  set M : ℝ := 1 + ∑ j ∈ range d, |(f.coeff j : ℝ)|
  set N₀ : ℕ := Nat.ceil (M * (d : ℝ)) + 2
  refine ⟨2 * d * N₀, fun N => ?_⟩
  -- For `N₀ ≤ n₁ < n₂`, `f(n₁) < f(n₂)` strictly!
  have hstrict : ∀ {n₁ n₂ : ℕ}, N₀ ≤ n₁ → n₁ < n₂ → f.eval (n₁ : ℤ) < f.eval (n₂ : ℤ) := by
    intro n₁ n₂ hn₁ hlt
    suffices hreal : ((f.eval (n₁ : ℤ) : ℤ) : ℝ) < ((f.eval (n₂ : ℤ) : ℤ) : ℝ) by exact_mod_cast hreal
    rw [hf_real n₁, hf_real n₂]
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · have hd_eq : d = 1 := hd1.symm
      rw [hd_eq]
      simp only [range_one, sum_singleton, pow_zero, mul_one, pow_one]
      have hlc_pos : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast had
      have hn12 : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
      nlinarith
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 0 < n₂)
    have hn₂_ge1 : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₂)
    have hdiff_ge1 : (1 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
      have : ((n₁ + 1 : ℕ) : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    have hmain_lead : ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1) ≤
        (f.leadingCoeff : ℝ) * ((n₂ : ℝ) ^ d - (n₁ : ℝ) ^ d) := by
      have hpow := pow_sub_pow_ge hd hn₁_pos hn₂_pos
      have hn12 : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
      have hn12_pow : (n₁ : ℝ) ^ d < (n₂ : ℝ) ^ d :=
        pow_lt_pow_left₀ hn12 hn₁_pos.le (by omega)
      rw [abs_sub_comm (n₁ : ℝ), abs_sub_comm ((n₁ : ℝ) ^ d),
        abs_of_pos (sub_pos.mpr hn12), abs_of_pos (sub_pos.mpr hn12_pow)] at hpow
      have hlc1 : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) := by exact_mod_cast had
      calc ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1)
          ≤ 1 * ((n₂ : ℝ) ^ d - (n₁ : ℝ) ^ d) := by linarith
        _ ≤ (f.leadingCoeff : ℝ) * ((n₂ : ℝ) ^ d - (n₁ : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hlc1 (by linarith)
    have hlow_err : |(∑ j ∈ range d, (f.coeff j : ℝ) * (n₂ : ℝ) ^ j) -
        (∑ j ∈ range d, (f.coeff j : ℝ) * (n₁ : ℝ) ^ j)| <
        ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_lt ?_
      have hterm : ∀ j ∈ range d,
          |(f.coeff j : ℝ) * (n₂ : ℝ) ^ j - (f.coeff j : ℝ) * (n₁ : ℝ) ^ j| ≤
            |(f.coeff j : ℝ)| * ((d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2)) := by
        intro j hj
        rw [mem_range] at hj
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by linarith)) (by positivity)
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hid : (n₂ : ℝ) ^ j - (n₁ : ℝ) ^ j =
              ((n₂ : ℝ) - (n₁ : ℝ)) * ∑ r ∈ range j, (n₂ : ℝ) ^ r * (n₁ : ℝ) ^ (j - 1 - r) := by
            clear * -
            induction j with
            | zero => simp
            | succ m ih =>
              rcases eq_or_ne m 0 with rfl | hm0
              · simp
              · simp only [Nat.add_sub_cancel]
                rw [sum_range_succ, Nat.sub_self m, pow_zero, mul_one, mul_add]
                have hstep : ((n₂ : ℝ) - (n₁ : ℝ)) * ∑ x ∈ range m, (n₂ : ℝ) ^ x * (n₁ : ℝ) ^ (m - x) =
                    (n₁ : ℝ) * (((n₂ : ℝ) - (n₁ : ℝ)) * ∑ x ∈ range m, (n₂ : ℝ) ^ x * (n₁ : ℝ) ^ (m - 1 - x)) := by
                  rw [mul_sum, ← mul_assoc, mul_comm (n₁ : ℝ), mul_assoc, mul_sum, mul_sum]
                  apply sum_congr rfl
                  intro r hr
                  rw [mem_range] at hr
                  rw [show m - r = (m - 1 - r) + 1 by omega, pow_succ]
                  ring
                rw [hstep, ← ih]
                ring
          rw [hid, abs_mul, abs_of_pos (by linarith : 0 < (n₂ : ℝ) - (n₁ : ℝ))]
          have hsum_le : |∑ r ∈ range j, (n₂ : ℝ) ^ r * (n₁ : ℝ) ^ (j - 1 - r)| ≤
              (j : ℝ) * (n₂ : ℝ) ^ (d - 2) := by
            rw [abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
            calc ∑ r ∈ range j, (n₂ : ℝ) ^ r * (n₁ : ℝ) ^ (j - 1 - r)
                ≤ ∑ r ∈ range j, (n₂ : ℝ) ^ r * (n₂ : ℝ) ^ (j - 1 - r) := by
                  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact pow_le_pow_left₀ hn₁_pos.le (by exact_mod_cast hlt.le) _
              _ = ∑ _r ∈ range j, (n₂ : ℝ) ^ (j - 1) := by
                  refine sum_congr rfl fun r hr => ?_
                  rw [mem_range] at hr
                  rw [← pow_add, show r + (j - 1 - r) = j - 1 by omega]
              _ = (j : ℝ) * (n₂ : ℝ) ^ (j - 1) := by simp [nsmul_eq_mul]
              _ ≤ (j : ℝ) * (n₂ : ℝ) ^ (d - 2) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₂_ge1 (by omega)) (Nat.cast_nonneg _)
          calc ((n₂ : ℝ) - (n₁ : ℝ)) * |∑ r ∈ range j, (n₂ : ℝ) ^ r * (n₁ : ℝ) ^ (j - 1 - r)|
              ≤ ((n₂ : ℝ) - (n₁ : ℝ)) * ((j : ℝ) * (n₂ : ℝ) ^ (d - 2)) :=
                mul_le_mul_of_nonneg_left hsum_le (by linarith)
            _ ≤ ((n₂ : ℝ) - (n₁ : ℝ)) * ((d : ℝ) * (n₂ : ℝ) ^ (d - 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)) (by linarith)
            _ = (d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by ring
      calc ∑ j ∈ range d, |(f.coeff j : ℝ) * (n₂ : ℝ) ^ j - (f.coeff j : ℝ) * (n₁ : ℝ) ^ j|
          ≤ ∑ j ∈ range d, |(f.coeff j : ℝ)| * ((d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2)) :=
            sum_le_sum hterm
        _ = (∑ j ∈ range d, |(f.coeff j : ℝ)|) * (d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by
            rw [← sum_mul]; ring
        _ < M * (d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by
            have hM_lt : ∑ j ∈ range d, |(f.coeff j : ℝ)| < M := by dsimp [M]; linarith
            have hpos_r : 0 < (d : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by
              have : 0 < (d : ℝ) := by exact_mod_cast hd
              positivity
            nlinarith
        _ < (n₂ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by
            have hN0_lt : M * (d : ℝ) < (n₂ : ℝ) := by
              have h1 : M * (d : ℝ) ≤ (Nat.ceil (M * (d : ℝ)) : ℝ) := Nat.le_ceil _
              have h2 : ((Nat.ceil (M * (d : ℝ)) + 2 : ℕ) : ℝ) < (n₂ : ℝ) := by
                exact_mod_cast (hn₁.trans_lt hlt)
              push_cast at h2
              linarith
            have hpos_r : 0 < ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2) := by positivity
            nlinarith
        _ = ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1) := by
            have hpow : (n₂ : ℝ) * (n₂ : ℝ) ^ (d - 2) = (n₂ : ℝ) ^ (d - 1) := by
              rw [mul_comm, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
            calc (n₂ : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 2)
                = ((n₂ : ℝ) - (n₁ : ℝ)) * ((n₂ : ℝ) * (n₂ : ℝ) ^ (d - 2)) := by ring
              _ = ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1) := by rw [hpow]
    have hlow_lt : (∑ j ∈ range d, (f.coeff j : ℝ) * (n₁ : ℝ) ^ j) -
        (∑ j ∈ range d, (f.coeff j : ℝ) * (n₂ : ℝ) ^ j) <
        ((n₂ : ℝ) - (n₁ : ℝ)) * (n₂ : ℝ) ^ (d - 1) :=
      (le_abs_self _).trans_lt ((abs_sub_comm _ _).trans_lt hlow_err)
    linarith
  -- Every colliding pair `(n₁, n₂)` with `n₁ ≠ n₂` has `min n₁ n₂ < N₀`
  let Bad := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
    p.1 ≠ p.2 ∧ f.eval (p.1 : ℤ) = f.eval (p.2 : ℤ)
  let LeftSmall := (Icc 1 N₀).biUnion fun n₁ =>
    ((Icc 1 N).filter fun n₂ : ℕ => f.eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image fun n₂ => (n₁, n₂)
  let RightSmall := (Icc 1 N₀).biUnion fun n₂ =>
    ((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (n₂ : ℤ)).image fun n₁ => (n₁, n₂)
  have hsub : Bad ⊆ LeftSmall ∪ RightSmall := by
    rintro ⟨n₁, n₂⟩ hp
    obtain ⟨hmem, hne, hev⟩ := mem_filter.mp hp
    obtain ⟨hn₁_mem, hn₂_mem⟩ := mem_product.mp hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsmall : n₁ < N₀ := by
        by_contra! hge
        exact (hstrict hge hlt).ne hev
      refine mem_union_left _ (mem_biUnion.mpr ⟨n₁, mem_Icc.mpr ⟨(mem_Icc.mp hn₁_mem).1, hsmall.le⟩, ?_⟩)
      exact mem_image.mpr ⟨n₂, mem_filter.mpr ⟨hn₂_mem, hev.symm⟩, rfl⟩
    · have hsmall : n₂ < N₀ := by
        by_contra! hge
        exact (hstrict hge hgt).ne hev.symm
      refine mem_union_right _ (mem_biUnion.mpr ⟨n₂, mem_Icc.mpr ⟨(mem_Icc.mp hn₂_mem).1, hsmall.le⟩, ?_⟩)
      exact mem_image.mpr ⟨n₁, mem_filter.mpr ⟨hn₁_mem, hev⟩, rfl⟩
  have hleft_le : #LeftSmall ≤ N₀ * d := by
    refine card_biUnion_le.trans ?_
    calc ∑ n₁ ∈ Icc 1 N₀, #(((Icc 1 N).filter fun n₂ : ℕ => f.eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image fun n₂ => (n₁, n₂))
        ≤ ∑ _n₁ ∈ Icc 1 N₀, d := by
          refine sum_le_sum fun n₁ _ => card_image_le.trans ?_
          exact poly_fiber_card_le_of_pos_deg hd (f.eval (n₁ : ℤ)) N
      _ = N₀ * d := by simp
  have hright_le : #RightSmall ≤ N₀ * d := by
    refine card_biUnion_le.trans ?_
    calc ∑ n₂ ∈ Icc 1 N₀, #(((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (n₂ : ℤ)).image fun n₁ => (n₁, n₂))
        ≤ ∑ _n₂ ∈ Icc 1 N₀, d := by
          refine sum_le_sum fun n₂ _ => card_image_le.trans ?_
          exact poly_fiber_card_le_of_pos_deg hd (f.eval (n₂ : ℤ)) N
      _ = N₀ * d := by simp
  calc #Bad ≤ #(LeftSmall ∪ RightSmall) := card_le_card hsub
    _ ≤ #LeftSmall + #RightSmall := card_union_le _ _
    _ ≤ N₀ * d + N₀ * d := Nat.add_le_add hleft_le hright_le
    _ = 2 * d * N₀ := by ring

private lemma separable_neg_map_rat {f : ℤ[X]}
    (h : (f.map (algebraMap ℤ ℚ)).Separable) :
    ((-f).map (algebraMap ℤ ℚ)).Separable := by
  rw [Polynomial.map_neg, Separable, derivative_neg]
  exact h.neg_left.neg_right

private lemma natAbs_coeff_tschirnhausRem_neg (f : ℤ[X]) (hdf : 2 ≤ f.natDegree) (k : ℕ) :
    ((tschirnhausRem (-f)).coeff k).natAbs = ((tschirnhausRem f).coeff k).natAbs := by
  set d := f.natDegree
  have hpoly_neg : tschirnhausPoly (-f) = C ((-1 : ℤ) ^ d) * (tschirnhausPoly f).comp (-X) := by
    set L := tschirnhausPoly (-f)
    set R := C ((-1 : ℤ) ^ d) * (tschirnhausPoly f).comp (-X)
    by_contra hne
    have hsub : L - R ≠ 0 := sub_ne_zero.mpr hne
    have hf0 : f ≠ 0 := by rintro rfl; simp [d] at hdf
    have had0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hshift_neg : ∀ n : ℤ, tschirnhausShift (-f) n = -tschirnhausShift f n := by
      intro n
      dsimp [tschirnhausShift]
      rw [natDegree_neg, leadingCoeff_neg, coeff_neg]
      ring
    have hev : ∀ n : ℕ, (L - R).eval (tschirnhausShift (-f) (n : ℤ)) = 0 := by
      intro n
      rw [eval_sub, sub_eq_zero]
      dsimp [L, R]
      have hdf_neg : 2 ≤ (-f).natDegree := by rwa [natDegree_neg]
      rw [tschirnhausPoly_eval (-f) hdf_neg (n : ℤ), eval_mul, eval_C, eval_comp]
      have hneg_ev : (-X : ℤ[X]).eval (tschirnhausShift (-f) (n : ℤ)) =
          tschirnhausShift f (n : ℤ) := by
        rw [eval_neg, eval_X, hshift_neg (n : ℤ), neg_neg]
      rw [hneg_ev, tschirnhausPoly_eval f hdf (n : ℤ)]
      simp only [natDegree_neg, leadingCoeff_neg, eval_neg]
      have hpow_ad : (-f.leadingCoeff) ^ (d - 1) = (-1 : ℤ) ^ (d - 1) * f.leadingCoeff ^ (d - 1) := by
        rw [neg_eq_neg_one_mul f.leadingCoeff, mul_pow]
      have hd1 : (-1 : ℤ) ^ (d - 1) * (-1 : ℤ) = (-1 : ℤ) ^ d := by
        rw [← pow_succ, show d - 1 + 1 = d by omega]
      rw [hpow_ad]
      calc (d : ℤ) ^ d * ((-1 : ℤ) ^ (d - 1) * f.leadingCoeff ^ (d - 1)) * -f.eval (n : ℤ)
          = ((-1 : ℤ) ^ (d - 1) * (-1 : ℤ)) * ((d : ℤ) ^ d * f.leadingCoeff ^ (d - 1) * f.eval (n : ℤ)) := by ring
        _ = (-1 : ℤ) ^ d * ((d : ℤ) ^ d * f.leadingCoeff ^ (d - 1) * f.eval (n : ℤ)) := by rw [hd1]
    have hinj : Function.Injective (fun n : ℕ => tschirnhausShift (-f) (n : ℤ)) := by
      intro a b hab
      dsimp [tschirnhausShift] at hab
      rw [natDegree_neg, leadingCoeff_neg] at hab
      have hmul_ne : (d : ℤ) * (-f.leadingCoeff) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (neg_ne_zero.mpr had0)
      have : (a : ℤ) = (b : ℤ) := mul_left_cancel₀ hmul_ne (by linarith)
      exact Int.ofNat_inj.mp this
    let S : Finset ℤ := (range ((L - R).natDegree + 1)).image
      (fun n : ℕ => tschirnhausShift (-f) (n : ℤ))
    have hcard : #S = (L - R).natDegree + 1 :=
      (card_image_of_injective _ hinj).trans (card_range _)
    have hle : #S ≤ (L - R).natDegree := by
      refine (card_le_card (t := (L - R).roots.toFinset) ?_).trans
        ((L - R).roots.toFinset_card_le.trans (L - R).card_roots')
      intro z hz
      obtain ⟨n, _, rfl⟩ := mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hsub).mpr (hev n))
    omega
  have hrem_id : tschirnhausRem (-f) = C ((-1 : ℤ) ^ d) * (tschirnhausRem f).comp (-X) := by
    rw [tschirnhausRem, hpoly_neg, natDegree_neg, tschirnhausPoly_eq_add_rem f,
      add_comp, pow_comp, X_comp, mul_add]
    have hxd : C ((-1 : ℤ) ^ d) * (-X : ℤ[X]) ^ d = X ^ d := by
      ext m
      rw [neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, coeff_C_mul]
      have h1 : ((-1 : ℤ[X]) ^ d * X ^ d) = C ((-1 : ℤ) ^ d) * X ^ d := by
        rw [← C_1, ← map_neg, ← C_pow]
      rw [h1, coeff_C_mul, coeff_X_pow]
      split_ifs
      · rw [← mul_assoc, ← mul_pow]; simp
      · simp
    rw [hxd]
    dsimp [d]
    ring
  rw [hrem_id, coeff_C_mul]
  have hcomp_neg : ∀ P : ℤ[X], (P.comp (-X)).coeff k = (-1 : ℤ) ^ k * P.coeff k := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [add_comp, coeff_add, ihp, ihq, coeff_add, mul_add]
    | monomial n a =>
      rw [monomial_comp, neg_eq_neg_one_mul (X : ℤ[X]), mul_pow]
      have h1 : (-1 : ℤ[X]) ^ n = C ((-1 : ℤ) ^ n) := by rw [← C_1, ← map_neg, ← C_pow]
      rw [h1, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
      split_ifs with hnk
      · subst hnk; ring
      · simp
  rw [hcomp_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  simp

private lemma two_poly_rational_case_collisions_le
    {f₁ f₂ : ℤ[X]}
    (hsep₁ : (f₁.map (algebraMap ℤ ℚ)).Separable)
    (hd : 2 ≤ f₁.natDegree) (hdeg : f₂.natDegree = f₁.natDegree)
    (hlc : f₂.leadingCoeff = f₁.leadingCoeff)
    (had : 0 < f₁.leadingCoeff)
    (hrem_dom : ∀ k < f₁.natDegree - 1,
      ((tschirnhausRem f₂).coeff k).natAbs ≤ ((tschirnhausRem f₁).coeff k).natAbs)
    {C₁ C₂ K_const : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hK_const : K_const =
      (f₁.natDegree : ℝ) * (C₁ + 4 * C₂ + ((f₁.natDegree : ℝ) * (f₁.leadingCoeff : ℝ)) ^ f₁.natDegree +
        |(f₂.coeff (f₁.natDegree - 1) : ℝ)| + 3) +
        ((f₁.natDegree : ℝ) + 2) * (C₂ + 1) +
        (2 * C₂ * (f₁.natDegree : ℝ) * (3 : ℝ) ^ f₁.natDegree + 1) + 4)
    {Y m₁ m₂ N μ₁ μ₂ : ℕ}
    (hY_ge1 : (1 : ℝ) ≤ (Y : ℝ))
    (hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (f₁.natDegree : ℝ)))
    (hμ₁_ge1 : 1 ≤ μ₁) (hμ_lt : μ₁ < μ₂) (hμ₂_le_Y : μ₂ ≤ Y)
    (hcoll_equiv : ∀ n₁ n₂ : ℕ,
      ((m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ)) ↔
        ((μ₂ : ℤ) ^ 2 * (tschirnhausPoly f₁).eval (tschirnhausShift f₁ (n₁ : ℤ)) =
          (μ₁ : ℤ) ^ 2 * (tschirnhausPoly f₂).eval (tschirnhausShift f₂ (n₂ : ℤ))))
    (hprox : ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ →
      (m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) →
      C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) →
      |(tschirnhausShift f₁ (n₁ : ℤ) : ℝ) -
          (((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (f₁.natDegree : ℝ))) *
            (tschirnhausShift f₂ (n₂ : ℤ) : ℝ)| ≤
        C₂ * (Y : ℝ) ^ 2 / (tschirnhausShift f₂ (n₂ : ℤ) : ℝ))
    (hsmall_u₂_card : ∀ W : ℝ, 0 ≤ W →
      (#((((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
          (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)).filter
        fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) : ℝ) ≤
        (f₁.natDegree : ℝ) * (W + |(f₂.coeff (f₁.natDegree - 1) : ℝ)| + 1))
    (hrat : ∃ q : ℚ, (q : ℝ) = ((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (f₁.natDegree : ℝ))) :
    (#(((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)) : ℝ) ≤
      K_const * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (f₁.natDegree : ℝ)) := by
  set d := f₁.natDegree
  set ad := f₁.leadingCoeff
  have hd2 : 2 ≤ f₂.natDegree := hdeg ▸ hd
  have had_pos : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set R₁ := tschirnhausRem f₁
  set R₂ := tschirnhausRem f₂
  set g₁ := tschirnhausPoly f₁
  set g₂ := tschirnhausPoly f₂
  set b₂ := f₂.coeff (d - 1)
  have hY4_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ 4 := one_le_pow₀ hY_ge1
  set α : ℝ := ((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ))
  have hμ₁_pos : (0 : ℝ) < (μ₁ : ℝ) := by exact_mod_cast hμ₁_ge1
  have hμ₂_pos : (0 : ℝ) < (μ₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_pos : 0 < (μ₁ : ℝ) / (μ₂ : ℝ) := div_pos hμ₁_pos hμ₂_pos
  have hfrac_lt : (μ₁ : ℝ) / (μ₂ : ℝ) < 1 := (div_lt_one hμ₂_pos).mpr (by exact_mod_cast hμ_lt)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hfrac_pos _
  have hα_lt : α < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (div_pos two_pos hd_pos)
  have hα_pow : α ^ d = (μ₁ : ℝ) ^ 2 / (μ₂ : ℝ) ^ 2 := by
    dsimp [α]
    rw [← Real.rpow_mul_natCast hfrac_pos.le, div_mul_cancel₀ _ hd_pos.ne',
      Real.rpow_ofNat, div_pow]
  let Coll := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
    (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)
  -- Case 1: `α = q ∈ ℚ`
-- Case 1: `α = q ∈ ℚ` (`0 < q < 1`, `q.den ≤ μ₂² ≤ Y²`)
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq ▸ hα_pos
    exact_mod_cast this
  have hq_lt1 : q < 1 := by
    have : (q : ℝ) < (1 : ℝ) := by simpa [hq] using hα_lt
    exact_mod_cast this
  have hqd_eq : q ^ d = ((μ₁ : ℚ) ^ 2) / ((μ₂ : ℚ) ^ 2) := by
    have : ((q ^ d : ℚ) : ℝ) = (((μ₁ : ℚ) ^ 2 / (μ₂ : ℚ) ^ 2 : ℚ) : ℝ) := by
      push_cast; rw [hq, hα_pow]
    exact_mod_cast this
  have hq_den_le : q.den ≤ Y ^ 2 := by
    have hnd : (q.num : ℚ) ^ d * (μ₂ : ℚ) ^ 2 = (μ₁ : ℚ) ^ 2 * (q.den : ℚ) ^ d := by
      have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      have h2 : (q * (q.den : ℚ)) ^ d * (μ₂ : ℚ) ^ 2 = (μ₁ : ℚ) ^ 2 * (q.den : ℚ) ^ d := by
        rw [mul_pow, hqd_eq]
        field_simp [show (μ₂ : ℚ) ≠ 0 by exact_mod_cast (by omega : μ₂ ≠ 0)]
      rwa [h1] at h2
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hint_eq : q.num.natAbs ^ d * μ₂ ^ 2 = μ₁ ^ 2 * q.den ^ d := by
      have h1 : q.num ^ d * (μ₂ : ℤ) ^ 2 = (μ₁ : ℤ) ^ 2 * (q.den : ℤ) ^ d := by
        exact_mod_cast hnd
      have h2 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      rw [← h2] at h1
      exact_mod_cast h1
    have hcop_qd : (q.num.natAbs ^ d).Coprime (q.den ^ d) := (q.reduced.pow d d)
    have hdvd_den : q.den ^ d ∣ μ₂ ^ 2 :=
      hcop_qd.symm.dvd_of_dvd_mul_left ⟨μ₁ ^ 2, by rw [hint_eq, mul_comm]⟩
    have hden_le_d : q.den ≤ q.den ^ d := Nat.le_self_pow (by omega) q.den
    exact hden_le_d.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))) hdvd_den).trans
      (Nat.pow_le_pow_left hμ₂_le_Y 2))
  set W₁ : ℝ := max (C₁ * (Y : ℝ)) ((C₂ + 1) * (Y : ℝ) ^ 4)
  have hW₁_nn : 0 ≤ W₁ := by positivity
  -- For `u₂ ≥ W₁`, `|q.den * u₁ - q.num * u₂| < 1` forces `u₁ = q * u₂`, and `g₁(q u₂) = q^d g₂(u₂)`!
  let H : ℚ[X] := (g₁.map (Int.castRingHom ℚ)).comp (C q * X) -
    C (q ^ d) * (g₂.map (Int.castRingHom ℚ))
  have hH_ne0 : H ≠ 0 := by
    obtain ⟨k, hk, hck_ne⟩ := exists_coeff_tschirnhausRem_ne_zero hsep₁ hd
    intro hH0
    have hcoeff0 : H.coeff k = 0 := by rw [hH0, coeff_zero]
    -- Compute `H.coeff k = (R₁.coeff k : ℚ) * q^k - q^d * (R₂.coeff k : ℚ)`
    have hH_k : H.coeff k = (R₁.coeff k : ℚ) * q ^ k - q ^ d * (R₂.coeff k : ℚ) := by
      dsimp [H, g₁, g₂]
      rw [tschirnhausPoly_eq_add_rem f₁, tschirnhausPoly_eq_add_rem f₂, hdeg,
        Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, map_X, add_comp, pow_comp,
        X_comp, mul_pow, ← C_pow, mul_add]
      have hk_ne_d : ¬ (k = d) := by omega
      have hcomp_k : ((R₁.map (Int.castRingHom ℚ)).comp (C q * X)).coeff k =
          (R₁.coeff k : ℚ) * q ^ k := by
        have : ∀ P : ℚ[X], (P.comp (C q * X)).coeff k = P.coeff k * q ^ k := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [add_comp, coeff_add, ih₁, ih₂, coeff_add, add_mul]
          | monomial n a =>
            rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
              coeff_monomial, coeff_monomial]
            split_ifs with hnk
            · subst hnk; ring
            · simp
        rw [this, coeff_map, eq_intCast]
      rw [coeff_sub, coeff_add, coeff_add, hcomp_k, coeff_C_mul, coeff_C_mul,
        coeff_X_pow, ite_eq_right hk_ne_d, coeff_map, eq_intCast]
      dsimp [R₁, R₂, d]
      ring
    rw [hH_k, sub_eq_zero] at hcoeff0
    have hreal_eq := congrArg (fun r : ℚ => |(r : ℝ)|) hcoeff0
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, hq, abs_mul,
      abs_of_pos (pow_pos hα_pos _)] at hreal_eq
    have hdom_k : |(R₂.coeff k : ℝ)| ≤ |(R₁.coeff k : ℝ)| := by
      have h1 : |(R₂.coeff k : ℝ)| = ((R₂.coeff k).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have h2 : |(R₁.coeff k : ℝ)| = ((R₁.coeff k).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [h1, h2]
      exact_mod_cast hrem_dom k hk
    have hc₁_pos : 0 < |(R₁.coeff k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hck_ne)
    have hα_strict : α ^ d < α ^ k := pow_lt_pow_right_of_lt_one₀ hα_pos hα_lt (by omega)
    have : α ^ d * |(R₂.coeff k : ℝ)| < |(R₁.coeff k : ℝ)| * α ^ k := by
      calc α ^ d * |(R₂.coeff k : ℝ)| ≤ α ^ d * |(R₁.coeff k : ℝ)| :=
            mul_le_mul_of_nonneg_left hdom_k (by positivity)
        _ = |(R₁.coeff k : ℝ)| * α ^ d := mul_comm _ _
        _ < |(R₁.coeff k : ℝ)| * α ^ k := mul_lt_mul_of_pos_left hα_strict hc₁_pos
    linarith
  have hH_deg : H.natDegree ≤ d := by
    dsimp [H]
    have hdeg_g : ∀ f : ℤ[X], 2 ≤ f.natDegree →
        (tschirnhausPoly f).map (Int.castRingHom ℚ) =
          X ^ f.natDegree + (tschirnhausRem f).map (Int.castRingHom ℚ) := by
      intro f _
      rw [tschirnhausPoly_eq_add_rem, Polynomial.map_add, Polynomial.map_pow, map_X]
    have hrem_deg : ∀ f : ℤ[X], 2 ≤ f.natDegree →
        ((tschirnhausRem f).map (Int.castRingHom ℚ)).natDegree ≤ f.natDegree := by
      intro f hdf
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_map, coeff_tschirnhausRem_eq_zero hdf (by omega), map_zero]
    have hg₁_deg : ((g₁.map (Int.castRingHom ℚ)).comp (C q * X)).natDegree ≤ d := by
      refine natDegree_comp_le.trans ?_
      have hlin_deg : (C q * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
      have hg₁_le : (g₁.map (Int.castRingHom ℚ)).natDegree ≤ d := by
        rw [hdeg_g f₁ hd]
        exact (natDegree_add_le _ _).trans (max_le (by simp [d]) (hrem_deg f₁ hd))
      calc (g₁.map (Int.castRingHom ℚ)).natDegree * (C q * X).natDegree
          ≤ d * 1 := Nat.mul_le_mul hg₁_le hlin_deg
        _ = d := Nat.mul_one d
    have hg₂_deg : (C (q ^ d) * (g₂.map (Int.castRingHom ℚ))).natDegree ≤ d := by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [hdeg_g f₂ hd2, hdeg]
      exact (natDegree_add_le _ _).trans (max_le (by simp [d]) (hdeg ▸ hrem_deg f₂ hd2))
    exact (natDegree_sub_le _ _).trans (max_le hg₁_deg hg₂_deg)
  -- Every `(n₁, n₂) ∈ Coll` with `u₂ ≥ W₁` has `u₁ = q * u₂` (uniquely determining `n₁` from `n₂`)
  -- and `(u₂ : ℚ) ∈ H.roots.toFinset` (at most `d` values of `n₂`)!
  let Tail₁ := Coll.filter fun p : ℕ × ℕ => W₁ ≤ (tschirnhausShift f₂ (p.2 : ℤ) : ℝ)
  have hTail₁_card : #Tail₁ ≤ d := by
    refine (card_le_card_of_injOn (fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℚ))
      (t := H.roots.toFinset) ?_ ?_).trans
      (H.roots.toFinset_card_le.trans (H.card_roots'.trans hH_deg))
    · rintro ⟨n₁, n₂⟩ hp
      obtain ⟨hcoll_p, hu₂_ge⟩ := mem_filter.mp hp
      obtain ⟨hprod_p, heq_p⟩ := mem_filter.mp hcoll_p
      have hn₁_ge1 : 1 ≤ n₁ := (mem_Icc.mp (mem_product.mp hprod_p).1).1
      have hu₂_C₁ : C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) :=
        (le_max_left _ _).trans hu₂_ge
      have hprox_p := hprox hn₁_ge1 heq_p hu₂_C₁
      set u₁_z := tschirnhausShift f₁ (n₁ : ℤ)
      set u₂_z := tschirnhausShift f₂ (n₂ : ℤ)
      have hu₂_W : (C₂ + 1) * (Y : ℝ) ^ 4 ≤ (u₂_z : ℝ) := (le_max_right _ _).trans hu₂_ge
      have hu₂_pos : (0 : ℝ) < (u₂_z : ℝ) := lt_of_lt_of_le (by positivity) hu₂_W
      have hlin_int : |(q.den * u₁_z - q.num * u₂_z : ℤ)| = (0 : ℤ) := by
        suffices hlt1 : |((q.den * u₁_z - q.num * u₂_z : ℤ) : ℝ)| < 1 by
          have habs_nat : (q.den * u₁_z - q.num * u₂_z : ℤ).natAbs < 1 := by
            have hcast : |((q.den * u₁_z - q.num * u₂_z : ℤ) : ℝ)| =
                ((q.den * u₁_z - q.num * u₂_z : ℤ).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [hcast] at hlt1
            exact_mod_cast hlt1
          have hz0 : (q.den * u₁_z - q.num * u₂_z : ℤ).natAbs = 0 := by omega
          simp [Int.natAbs_eq_zero.mp hz0]
        have hq_nd : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
          have h1 : (q : ℝ) * (q.den : ℝ) = ((q * (q.den : ℚ) : ℚ) : ℝ) := by push_cast; rfl
          rw [h1, Rat.mul_den_eq_num, Rat.cast_intCast]
        have hrew : ((q.den * u₁_z - q.num * u₂_z : ℤ) : ℝ) =
            (q.den : ℝ) * ((u₁_z : ℝ) - α * (u₂_z : ℝ)) := by
          push_cast
          rw [hq_nd, hq]
          ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hden_r : (q.den : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hq_den_le
        calc (q.den : ℝ) * |(u₁_z : ℝ) - α * (u₂_z : ℝ)|
            ≤ (Y : ℝ) ^ 2 * (C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ)) :=
              mul_le_mul hden_r hprox_p (abs_nonneg _) (by positivity)
          _ = (C₂ * (Y : ℝ) ^ 4) / (u₂_z : ℝ) := by ring
          _ < 1 := (div_lt_one hu₂_pos).mpr (by linarith [hY4_ge1])
      have hu₁_eq_qu₂ : (u₁_z : ℚ) = q * (u₂_z : ℚ) := by
        have hz0 : (q.den : ℤ) * u₁_z - q.num * u₂_z = 0 := abs_eq_zero.mp hlin_int
        have hq0 : (q.den : ℚ) * (u₁_z : ℚ) = (q.num : ℚ) * (u₂_z : ℚ) := by
          have : (q.den : ℤ) * u₁_z = q.num * u₂_z := sub_eq_zero.mp hz0
          exact_mod_cast this
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        rw [← Rat.num_div_den q]
        field_simp [hden0]
        linarith
      have hH_eval : H.eval (u₂_z : ℚ) = 0 := by
        dsimp [H]
        rw [eval_sub, eval_comp, eval_mul, eval_C, eval_X, ← hu₁_eq_qu₂, eval_mul, eval_C,
          eval_map_intCast, eval_map_intCast, hqd_eq]
        have hg_z := (hcoll_equiv n₁ n₂).mp heq_p
        have hg_q : (μ₂ : ℚ) ^ 2 * ((g₁.eval u₁_z : ℤ) : ℚ) =
            (μ₁ : ℚ) ^ 2 * ((g₂.eval u₂_z : ℤ) : ℚ) := by
          exact_mod_cast hg_z
        have hμ₂_q : (μ₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hμ₂_q]
        linarith
      exact Multiset.mem_toFinset.mpr ((mem_roots hH_ne0).mpr hH_eval)
    · rintro ⟨n₁, n₂⟩ hp ⟨n₁', n₂'⟩ hp' heq_u₂
      dsimp at heq_u₂
      have hshift₂_eq : tschirnhausShift f₂ (n₂ : ℤ) = tschirnhausShift f₂ (n₂' : ℤ) := by
        exact_mod_cast heq_u₂
      have hn₂_eq : n₂ = n₂' := by
        dsimp [tschirnhausShift] at hshift₂_eq
        rw [hdeg, hlc] at hshift₂_eq
        have hmul_ne : (d : ℤ) * ad ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) had.ne'
        exact Int.ofNat_inj.mp (mul_left_cancel₀ hmul_ne (by linarith))
      subst hn₂_eq
      -- Show `u₁ = u₁'` because both are within `C₂ Y² / u₂ < 1 / 2` of `α u₂`!
      obtain ⟨hcoll_p, hu₂_ge⟩ := mem_filter.mp hp
      obtain ⟨hcoll_p', _⟩ := mem_filter.mp hp'
      have hn₁_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p).1).1).1
      have hn₁'_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p').1).1).1
      have hu₂_C₁ : C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) :=
        (le_max_left _ _).trans hu₂_ge
      have hp1 := hprox hn₁_ge1 (mem_filter.mp hcoll_p).2 hu₂_C₁
      have hp2 := hprox hn₁'_ge1 (mem_filter.mp hcoll_p').2 hu₂_C₁
      have hu₂_W : (C₂ + 1) * (Y : ℝ) ^ 4 ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) :=
        (le_max_right _ _).trans hu₂_ge
      -- Even better: for `u₂ ≥ (2 * C₂ + 1) * Y^4`... wait: above we ALREADY showed `q.den * u₁ - q.num * u₂ = 0`!
      -- Wait: `q.den * u₁ = q.num * u₂` AND `q.den * u₁' = q.num * u₂` IMMEDIATELY gives `u₁ = u₁'`!!
      set u₁_z := tschirnhausShift f₁ (n₁ : ℤ)
      set u₁'_z := tschirnhausShift f₁ (n₁' : ℤ)
      set u₂_z := tschirnhausShift f₂ (n₂ : ℤ)
      have hu₂_pos : (0 : ℝ) < (u₂_z : ℝ) := lt_of_lt_of_le (by positivity) hu₂_W
      have hq_nd : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
        have h1 : (q : ℝ) * (q.den : ℝ) = ((q * (q.den : ℚ) : ℚ) : ℝ) := by push_cast; rfl
        rw [h1, Rat.mul_den_eq_num, Rat.cast_intCast]
      have hden_r : (q.den : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hq_den_le
      have hzero_of : ∀ u : ℤ, |(u : ℝ) - α * (u₂_z : ℝ)| ≤ C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ) →
          (q.den : ℤ) * u = q.num * u₂_z := by
        intro u hub
        suffices hlt1 : |(((q.den : ℤ) * u - q.num * u₂_z : ℤ) : ℝ)| < 1 by
          have habs_nat : ((q.den : ℤ) * u - q.num * u₂_z).natAbs < 1 := by
            have hcast : |(((q.den : ℤ) * u - q.num * u₂_z : ℤ) : ℝ)| =
                (((q.den : ℤ) * u - q.num * u₂_z).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [hcast] at hlt1
            exact_mod_cast hlt1
          have hz0 : ((q.den : ℤ) * u - q.num * u₂_z).natAbs = 0 := by omega
          exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz0)
        have hrew : (((q.den : ℤ) * u - q.num * u₂_z : ℤ) : ℝ) =
            (q.den : ℝ) * ((u : ℝ) - α * (u₂_z : ℝ)) := by
          push_cast; rw [hq_nd, hq]; ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (q.den : ℝ) * |(u : ℝ) - α * (u₂_z : ℝ)|
            ≤ (Y : ℝ) ^ 2 * (C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ)) :=
              mul_le_mul hden_r hub (abs_nonneg _) (by positivity)
          _ = (C₂ * (Y : ℝ) ^ 4) / (u₂_z : ℝ) := by ring
          _ < 1 := (div_lt_one hu₂_pos).mpr (by linarith [hY4_ge1])
      have he1 := hzero_of u₁_z hp1
      have he2 := hzero_of u₁'_z hp2
      have hu₁_eq : u₁_z = u₁'_z :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.den_pos.ne') (he1.trans he2.symm)
      dsimp [u₁_z, u₁'_z, tschirnhausShift] at hu₁_eq
      have hmul_ne : (d : ℤ) * ad ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) had.ne'
      have hn₁_eq : n₁ = n₁' := Int.ofNat_inj.mp (mul_left_cancel₀ hmul_ne (by linarith))
      exact Prod.ext hn₁_eq rfl
  -- Combine `< W₁` and `≥ W₁` in Case 1
  have hsplit₁ : #Coll ≤ #(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W₁) +
      #Tail₁ := by
    have hcov : Coll ⊆ (Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W₁) ∪
        Tail₁ := by
      intro p hp
      rcases lt_or_ge ((tschirnhausShift f₂ (p.2 : ℤ) : ℝ)) W₁ with hlt | hge
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hlt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hge⟩)
    exact (card_le_card hcov).trans (card_union_le _ _)
  have hW₁_le : W₁ ≤ (C₁ + C₂ + 1) * (Y : ℝ) ^ 4 := by
    have hY_le_Y4 : (Y : ℝ) ≤ (Y : ℝ) ^ 4 := le_self_pow₀ hY_ge1 (by decide)
    refine max_le ?_ ?_
    · calc C₁ * (Y : ℝ) ≤ C₁ * (Y : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hY_le_Y4 hC₁_pos.le
        _ ≤ (C₁ + C₂ + 1) * (Y : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hK_nn : 0 ≤ K_const := by rw [hK_const]; positivity
  calc (#Coll : ℝ)
      ≤ (#(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W₁) : ℝ) + (#Tail₁ : ℝ) := by
        exact_mod_cast hsplit₁
    _ ≤ (d : ℝ) * (W₁ + |(b₂ : ℝ)| + 1) + (d : ℝ) :=
        add_le_add (hsmall_u₂_card W₁ hW₁_nn) (by exact_mod_cast hTail₁_card)
    _ = (d : ℝ) * (W₁ + (|(b₂ : ℝ)| + 2)) := by ring
    _ ≤ (d : ℝ) * ((C₁ + C₂ + 1) * (Y : ℝ) ^ 4 + (|(b₂ : ℝ)| + 2) * (Y : ℝ) ^ 4) := by
        have hbY : |(b₂ : ℝ)| + 2 ≤ (|(b₂ : ℝ)| + 2) * (Y : ℝ) ^ 4 :=
          le_mul_of_one_le_right (by positivity) hY4_ge1
        exact mul_le_mul_of_nonneg_left (add_le_add hW₁_le hbY) hd_pos.le
    _ = ((d : ℝ) * (C₁ + C₂ + |(b₂ : ℝ)| + 3)) * (Y : ℝ) ^ 4 := by ring
    _ ≤ K_const * (Y : ℝ) ^ 4 * 1 := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hK_const]
        have hpos1 : 0 ≤ (d : ℝ) * (3 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d) := by positivity
        have hpos2 : 0 ≤ ((d : ℝ) + 2) * (C₂ + 1) + (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) + 4 := by positivity
        linarith
    _ ≤ K_const * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_rpow_ge1 (mul_nonneg hK_nn (by positivity))

private lemma two_poly_irrational_case_collisions_le
    {f₁ f₂ : ℤ[X]}
    (hd : 2 ≤ f₁.natDegree) (hdeg : f₂.natDegree = f₁.natDegree)
    (hlc : f₂.leadingCoeff = f₁.leadingCoeff)
    (had : 0 < f₁.leadingCoeff)
    {C₁ C₂ K_const : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hK_const : K_const =
      (f₁.natDegree : ℝ) * (C₁ + 4 * C₂ + ((f₁.natDegree : ℝ) * (f₁.leadingCoeff : ℝ)) ^ f₁.natDegree +
        |(f₂.coeff (f₁.natDegree - 1) : ℝ)| + 3) +
        ((f₁.natDegree : ℝ) + 2) * (C₂ + 1) +
        (2 * C₂ * (f₁.natDegree : ℝ) * (3 : ℝ) ^ f₁.natDegree + 1) + 4)
    {Y m₁ m₂ N μ₁ μ₂ : ℕ}
    (hY_ge1 : (1 : ℝ) ≤ (Y : ℝ)) (hN_ge1 : (1 : ℝ) ≤ (N : ℝ))
    (hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (f₁.natDegree : ℝ)))
    (hμ_cop : μ₁.Coprime μ₂)
    (hμ₁_ge1 : 1 ≤ μ₁) (hμ_lt : μ₁ < μ₂) (hμ₂_le_Y : μ₂ ≤ Y)
    (hprox : ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ →
      (m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) →
      C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) →
      |(tschirnhausShift f₁ (n₁ : ℤ) : ℝ) -
          (((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (f₁.natDegree : ℝ))) *
            (tschirnhausShift f₂ (n₂ : ℤ) : ℝ)| ≤
        C₂ * (Y : ℝ) ^ 2 / (tschirnhausShift f₂ (n₂ : ℤ) : ℝ))
    (hsmall_u₂_card : ∀ W : ℝ, 0 ≤ W →
      (#((((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
          (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)).filter
        fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) : ℝ) ≤
        (f₁.natDegree : ℝ) * (W + |(f₂.coeff (f₁.natDegree - 1) : ℝ)| + 1))
    (hrat : ¬ ∃ q : ℚ, (q : ℝ) = ((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (f₁.natDegree : ℝ))) :
    (#(((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)) : ℝ) ≤
      K_const * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (f₁.natDegree : ℝ)) := by
  set d := f₁.natDegree
  set ad := f₁.leadingCoeff
  have had_pos : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set b₂ := f₂.coeff (d - 1)
  have hY4_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ 4 := one_le_pow₀ hY_ge1
  set α : ℝ := ((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ))
  have hμ₂_pos : (0 : ℝ) < (μ₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let Coll := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
    (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)
-- Case 2: `α ∉ ℚ` — use root-circle Liouville separation + single threshold `V`!
  have hliouv := liouville_root_circle hd hμ₁_ge1 hμ_lt hμ_cop hrat
  set V : ℝ := max ((C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2)
    (((d : ℝ) * (ad : ℝ)) ^ (d - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ)))
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let Tail₂ := Coll.filter fun p : ℕ × ℕ => V ≤ (tschirnhausShift f₂ (p.2 : ℤ) : ℝ)
  -- On `Tail₂`, `Prod.snd` is injective (`|u₁ - u₁'| ≤ 2 C₂ Y² / V ≤ 1 / 2 < 1`)!
  have hTail₂_inj : Set.InjOn Prod.snd (Tail₂ : Set (ℕ × ℕ)) := by
    rintro ⟨n₁, n₂⟩ hp ⟨n₁', n₂'⟩ hp' hn₂_eq
    dsimp at hn₂_eq
    subst hn₂_eq
    obtain ⟨hcoll_p, hu₂_ge⟩ := mem_filter.mp hp
    obtain ⟨hcoll_p', _⟩ := mem_filter.mp hp'
    have hn₁_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p).1).1).1
    have hn₁'_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p').1).1).1
    have hY_le_Y2 : (Y : ℝ) ≤ (Y : ℝ) ^ 2 := le_self_pow₀ hY_ge1 (by decide)
    have hu₂_V1 : (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2 ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) :=
      (le_max_left _ _).trans hu₂_ge
    have hu₂_C₁ : C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) := by
      have : C₁ * (Y : ℝ) ≤ C₁ * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hY_le_Y2 (by positivity)
      have : C₁ * (Y : ℝ) ^ 2 ≤ (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hp1 := hprox hn₁_ge1 (mem_filter.mp hcoll_p).2 hu₂_C₁
    have hp2 := hprox hn₁'_ge1 (mem_filter.mp hcoll_p').2 hu₂_C₁
    set u₁_z := tschirnhausShift f₁ (n₁ : ℤ)
    set u₁'_z := tschirnhausShift f₁ (n₁' : ℤ)
    set u₂_z := tschirnhausShift f₂ (n₂ : ℤ)
    have hu₂_pos : (0 : ℝ) < (u₂_z : ℝ) := lt_of_lt_of_le (by positivity) hu₂_V1
    have hdiff_lt1 : |((u₁_z - u₁'_z : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |(u₁_z : ℝ) - (u₁'_z : ℝ)|
          = |((u₁_z : ℝ) - α * (u₂_z : ℝ)) - ((u₁'_z : ℝ) - α * (u₂_z : ℝ))| := by ring_nf
        _ ≤ |(u₁_z : ℝ) - α * (u₂_z : ℝ)| + |(u₁'_z : ℝ) - α * (u₂_z : ℝ)| := abs_sub _ _
        _ ≤ C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ) + C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ) := add_le_add hp1 hp2
        _ = (2 * C₂ * (Y : ℝ) ^ 2) / (u₂_z : ℝ) := by ring
        _ < 1 := (div_lt_one hu₂_pos).mpr (by
            have : 2 * C₂ * (Y : ℝ) ^ 2 < (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
            linarith)
    have habs_nat : (u₁_z - u₁'_z).natAbs < 1 := by
      have hcast : |((u₁_z - u₁'_z : ℤ) : ℝ)| = ((u₁_z - u₁'_z).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hcast] at hdiff_lt1
      exact_mod_cast hdiff_lt1
    have hu₁_eq : u₁_z = u₁'_z := sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
    dsimp [u₁_z, u₁'_z, tschirnhausShift] at hu₁_eq
    have hmul_ne : (d : ℤ) * ad ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) had.ne'
    have hn₁_eq : n₁ = n₁' := Int.ofNat_inj.mp (mul_left_cancel₀ hmul_ne (by linarith))
    exact Prod.ext hn₁_eq rfl
  -- Pairwise gap on `S₂ := Tail₂.image Prod.snd ⊆ Icc 1 N`!
  let S₂ := Tail₂.image Prod.snd
  have hS₂_sub : S₂ ⊆ Icc 1 N := by
    intro n₂ hn₂
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn₂
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  set Δ : ℝ := (N : ℝ) ^ (1 / (d : ℝ)) / ((2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * (Y : ℝ) ^ 4)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hS₂_gap : ∀ x ∈ S₂, ∀ y ∈ S₂, x < y → Δ ≤ (y : ℝ) - (x : ℝ) := by
    intro n₂ hn₂ n₂' hn₂' hlt
    obtain ⟨⟨n₁, n₂_p⟩, hp, heq_p⟩ := mem_image.mp hn₂
    obtain ⟨⟨n₁', n₂'_p⟩, hp', heq_p'⟩ := mem_image.mp hn₂'
    dsimp at heq_p heq_p'
    rw [heq_p] at hp
    rw [heq_p'] at hp'
    clear n₂_p heq_p n₂'_p heq_p'
    obtain ⟨hcoll_p, hu₂_ge⟩ := mem_filter.mp hp
    obtain ⟨hcoll_p', hu₂'_ge⟩ := mem_filter.mp hp'
    have hn₁_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p).1).1).1
    have hn₁'_ge1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p').1).1).1
    have hY_le_Y2 : (Y : ℝ) ≤ (Y : ℝ) ^ 2 := le_self_pow₀ hY_ge1 (by decide)
    have hu₂_C₁ : C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) := by
      have h1 : C₁ * (Y : ℝ) ≤ C₁ * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hY_le_Y2 (by positivity)
      have h2 : C₁ * (Y : ℝ) ^ 2 ≤ (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact (h1.trans h2).trans ((le_max_left _ _).trans hu₂_ge)
    have hu₂'_C₁ : C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂' : ℤ) : ℝ) := by
      have h1 : C₁ * (Y : ℝ) ≤ C₁ * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hY_le_Y2 (by positivity)
      have h2 : C₁ * (Y : ℝ) ^ 2 ≤ (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact (h1.trans h2).trans ((le_max_left _ _).trans hu₂'_ge)
    have hp1 := hprox hn₁_ge1 (mem_filter.mp hcoll_p).2 hu₂_C₁
    have hp2 := hprox hn₁'_ge1 (mem_filter.mp hcoll_p').2 hu₂'_C₁
    set u₁_z := tschirnhausShift f₁ (n₁ : ℤ)
    set u₁'_z := tschirnhausShift f₁ (n₁' : ℤ)
    set u₂_z := tschirnhausShift f₂ (n₂ : ℤ)
    set u₂'_z := tschirnhausShift f₂ (n₂' : ℤ)
    set b_nat : ℕ := d * ad.natAbs * (n₂' - n₂)
    have hb_ge1 : 1 ≤ b_nat := by
      have had_abs : 1 ≤ ad.natAbs := Int.natAbs_pos.mpr had.ne'
      have hdiff_pos : 1 ≤ n₂' - n₂ := by omega
      dsimp [b_nat]
      exact Nat.mul_pos (Nat.mul_pos (by omega) had_abs) hdiff_pos
    have hb_cast : (b_nat : ℝ) = (d : ℝ) * (ad : ℝ) * ((n₂' : ℝ) - (n₂ : ℝ)) := by
      have had_r : (ad.natAbs : ℝ) = (ad : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg had.le]
      dsimp [b_nat]
      rw [Nat.cast_mul, Nat.cast_mul, had_r, Nat.cast_sub hlt.le]
    have hu_diff_eq : (u₂'_z : ℝ) - (u₂_z : ℝ) = (b_nat : ℝ) := by
      dsimp [u₂'_z, u₂_z, tschirnhausShift]
      rw [hdeg, hlc, hb_cast]
      push_cast; ring
    have hliouv_step := hliouv (u₁'_z - u₁_z) b_nat hb_ge1
    have htri_ub : |((u₁'_z - u₁_z : ℤ) : ℝ) - α * (b_nat : ℝ)| ≤ 2 * C₂ * (Y : ℝ) ^ 2 / V := by
      have hrew : ((u₁'_z - u₁_z : ℤ) : ℝ) - α * (b_nat : ℝ) =
          ((u₁'_z : ℝ) - α * (u₂'_z : ℝ)) - ((u₁_z : ℝ) - α * (u₂_z : ℝ)) := by
        rw [← hu_diff_eq]; push_cast; ring
      rw [hrew]
      refine (abs_sub _ _).trans ?_
      have h1 : C₂ * (Y : ℝ) ^ 2 / (u₂'_z : ℝ) ≤ C₂ * (Y : ℝ) ^ 2 / V :=
        div_le_div_of_nonneg_left (by positivity) hV_pos hu₂'_ge
      have h2 : C₂ * (Y : ℝ) ^ 2 / (u₂_z : ℝ) ≤ C₂ * (Y : ℝ) ^ 2 / V :=
        div_le_div_of_nonneg_left (by positivity) hV_pos hu₂_ge
      calc |(u₁'_z : ℝ) - α * (u₂'_z : ℝ)| + |(u₁_z : ℝ) - α * (u₂_z : ℝ)|
          ≤ C₂ * (Y : ℝ) ^ 2 / V + C₂ * (Y : ℝ) ^ 2 / V := add_le_add (hp2.trans h1) (hp1.trans h2)
        _ = 2 * C₂ * (Y : ℝ) ^ 2 / V := by ring
    have hμ₂_le_r : (μ₂ : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 :=
      pow_le_pow_left₀ hμ₂_pos.le (by exact_mod_cast hμ₂_le_Y) 2
    have hliouv_Y : 1 / ((d : ℝ) * (3 : ℝ) ^ d * (Y : ℝ) ^ 2 * (b_nat : ℝ) ^ (d - 1)) ≤
        2 * C₂ * (Y : ℝ) ^ 2 / V := by
      refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans
        (hliouv_step.trans htri_ub)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hμ₂_le_r (by positivity)) (by positivity)
    set K_den : ℝ := (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * (Y : ℝ) ^ 4
    have hK_den_ge1 : 1 ≤ K_den := by
      have h1 : 1 ≤ 2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1 := by
        linarith [show 0 ≤ 2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d by positivity]
      exact one_le_mul_of_one_le_of_one_le h1 hY4_ge1
    have hV_le_b : V ≤ K_den * (b_nat : ℝ) ^ (d - 1) := by
      have hden1_pos : 0 < (d : ℝ) * (3 : ℝ) ^ d * (Y : ℝ) ^ 2 * (b_nat : ℝ) ^ (d - 1) := by positivity
      have hcross := (div_le_div_iff₀ hden1_pos hV_pos).mp hliouv_Y
      have hpos_extra : 0 ≤ (Y : ℝ) ^ 4 * (b_nat : ℝ) ^ (d - 1) := by positivity
      dsimp [K_den]
      linarith [show 2 * C₂ * (Y : ℝ) ^ 2 * ((d : ℝ) * (3 : ℝ) ^ d * (Y : ℝ) ^ 2 * (b_nat : ℝ) ^ (d - 1)) =
        (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d) * (Y : ℝ) ^ 4 * (b_nat : ℝ) ^ (d - 1) by ring]
    have hN_pow_d1 : ((N : ℝ) ^ (1 / (d : ℝ))) ^ (d - 1) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
      congr 1
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hd_sub]
      field_simp [hd_pos.ne']
    have hpow_cmp : ((d : ℝ) * (ad : ℝ) * Δ) ^ (d - 1) ≤ (b_nat : ℝ) ^ (d - 1) := by
      rw [mul_pow]
      have hΔ_pow : Δ ^ (d - 1) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) / K_den ^ (d - 1) := by
        dsimp [Δ, K_den]; rw [div_pow, hN_pow_d1]
      rw [hΔ_pow, mul_div_assoc', div_le_iff₀ (pow_pos (by linarith) _)]
      have hK_pow : K_den ≤ K_den ^ (d - 1) := le_self_pow₀ hK_den_ge1 (by omega)
      calc ((d : ℝ) * (ad : ℝ)) ^ (d - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ))
          ≤ V := le_max_right _ _
        _ ≤ K_den * (b_nat : ℝ) ^ (d - 1) := hV_le_b
        _ ≤ K_den ^ (d - 1) * (b_nat : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hK_pow (by positivity)
        _ = (b_nat : ℝ) ^ (d - 1) * K_den ^ (d - 1) := mul_comm _ _
    have hbase_cmp : (d : ℝ) * (ad : ℝ) * Δ ≤ (b_nat : ℝ) := by
      by_contra! hgt
      exact (not_lt_of_ge hpow_cmp)
        (pow_lt_pow_left₀ hgt (by positivity) (by omega))
    rw [hb_cast] at hbase_cmp
    exact le_of_mul_le_mul_left hbase_cmp (mul_pos hd_pos had_pos)
  have hTail₂_card : (#Tail₂ : ℝ) ≤
      (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) + 1 := by
    have heq_card : #Tail₂ = #S₂ := (card_image_of_injOn hTail₂_inj).symm
    rw [heq_card]
    refine (card_le_of_pairwise_gap hS₂_sub hΔ_pos hS₂_gap).trans ?_
    have hdiv_eq : (N : ℝ) / Δ =
        (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      dsimp [Δ]
      rw [div_div_eq_mul_div, mul_comm (N : ℝ)]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN_split : (N : ℝ) / (N : ℝ) ^ (1 / (d : ℝ)) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
      rw [mul_div_assoc, hN_split]
    rw [hdiv_eq]
  have hsplit₂ : #Coll ≤ #(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < V) +
      #Tail₂ := by
    have hcov : Coll ⊆ (Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < V) ∪
        Tail₂ := by
      intro p hp
      rcases lt_or_ge ((tschirnhausShift f₂ (p.2 : ℤ) : ℝ)) V with hlt | hge
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hlt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hge⟩)
    exact (card_le_card hcov).trans (card_union_le _ _)
  have hV_le : V ≤ (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) *
      (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hY2_le_Y4 : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ 4 := pow_le_pow_right₀ hY_ge1 (by decide)
    have hdad_ge1 : (1 : ℝ) ≤ (d : ℝ) * (ad : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hd)
      have h2 : (1 : ℝ) ≤ (ad : ℝ) := by exact_mod_cast had
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hdad_le : ((d : ℝ) * (ad : ℝ)) ^ (d - 1) ≤ ((d : ℝ) * (ad : ℝ)) ^ d :=
      pow_le_pow_right₀ hdad_ge1 (by omega)
    refine max_le ?_ ?_
    · calc (C₁ + 4 * C₂ + 1) * (Y : ℝ) ^ 2
          ≤ (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * (Y : ℝ) ^ 4 :=
            mul_le_mul (by linarith [show 0 ≤ ((d : ℝ) * (ad : ℝ)) ^ d by positivity])
              hY2_le_Y4 (by positivity) (by positivity)
        _ ≤ (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * (Y : ℝ) ^ 4 *
              (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hN_rpow_ge1
    · calc ((d : ℝ) * (ad : ℝ)) ^ (d - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ))
          ≤ ((C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by linarith [hdad_le, show 0 ≤ C₁ + 4 * C₂ by positivity])
              (by positivity)
        _ ≤ (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * (Y : ℝ) ^ 4 *
              (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            gcongr
  set B_unit : ℝ := (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ))
  have hB_ge1 : 1 ≤ B_unit := one_le_mul_of_one_le_of_one_le hY4_ge1 hN_rpow_ge1
  calc (#Coll : ℝ)
      ≤ (#(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < V) : ℝ) +
          (#Tail₂ : ℝ) := by exact_mod_cast hsplit₂
    _ ≤ (d : ℝ) * (V + |(b₂ : ℝ)| + 1) +
          ((2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * B_unit + 1) :=
        add_le_add (hsmall_u₂_card V hV_pos.le) (by simpa only [B_unit, mul_assoc] using hTail₂_card)
    _ ≤ (d : ℝ) * ((C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * B_unit + (|(b₂ : ℝ)| + 2) * B_unit) +
          ((2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) * B_unit + 1 * B_unit) := by
        have hv' : V ≤ (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * B_unit := by
          simpa only [B_unit, mul_assoc] using hV_le
        have hb_u : |(b₂ : ℝ)| + 1 ≤ (|(b₂ : ℝ)| + 2) * B_unit := by
          calc |(b₂ : ℝ)| + 1 ≤ (|(b₂ : ℝ)| + 2) * 1 := by linarith
            _ ≤ (|(b₂ : ℝ)| + 2) * B_unit := mul_le_mul_of_nonneg_left hB_ge1 (by positivity)
        have hd_part : (d : ℝ) * (V + |(b₂ : ℝ)| + 1) ≤
            (d : ℝ) * ((C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + 1) * B_unit + (|(b₂ : ℝ)| + 2) * B_unit) :=
          mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
        linarith
    _ = ((d : ℝ) * (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + |(b₂ : ℝ)| + 3) +
          (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) + 1) * B_unit := by ring
    _ ≤ K_const * B_unit := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hK_const]
        have : 0 ≤ ((d : ℝ) + 2) * (C₂ + 1) := by positivity
        linarith
    _ = K_const * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by dsimp [B_unit]; ring

/-- **Uniform two-polynomial off-diagonal squareclass collision bound**:
Let `f₁, f₂ ∈ ℤ[X]` have equal degree `d ≥ 2` and equal nonzero leading coefficient, with `f₁`
separable over `ℚ` and `|(tschirnhausRem f₂).coeff k| ≤ |(tschirnhausRem f₁).coeff k|` for all
`k < d - 1`. Then there exists `C > 0` depending only on `(f₁, f₂)` such that for every `Y ≥ 1`,
every `1 ≤ m₁ < m₂ ≤ Y`, and every `N ≥ 1`,
`#{(n₁, n₂) ∈ [1, N]² : m₂² f₁(n₁) = m₁² f₂(n₂)} ≤ C * Y⁴ * N^{1 - 1 / d}`. -/
theorem two_poly_off_diagonal_collisions_le {f₁ f₂ : ℤ[X]}
    (hsep₁ : (f₁.map (algebraMap ℤ ℚ)).Separable)
    (hd : 2 ≤ f₁.natDegree) (hdeg : f₂.natDegree = f₁.natDegree)
    (hlc : f₂.leadingCoeff = f₁.leadingCoeff)
    (hrem_dom : ∀ k < f₁.natDegree - 1,
      ((tschirnhausRem f₂).coeff k).natAbs ≤ ((tschirnhausRem f₁).coeff k).natAbs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y m₁ m₂ N : ℕ),
      1 ≤ m₁ → m₁ < m₂ → m₂ ≤ Y → 1 ≤ N →
      (#(((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
          (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)) : ℝ) ≤
        C * (Y : ℝ) ^ 4 * (N : ℝ) ^ (1 - 1 / (f₁.natDegree : ℝ)) := by
  -- Reduce to `f₁.leadingCoeff > 0` by negating both `f₁` and `f₂` if needed
  wlog had : 0 < f₁.leadingCoeff generalizing f₁ f₂
  · have hf₁0 : f₁ ≠ 0 := by intro h0; simp [h0] at hd
    have hlc_ne : f₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf₁0
    have had_neg : 0 < (-f₁).leadingCoeff := by rw [leadingCoeff_neg]; omega
    have hsep_neg : ((-f₁).map (algebraMap ℤ ℚ)).Separable := separable_neg_map_rat hsep₁
    have hd_neg : 2 ≤ (-f₁).natDegree := by rwa [natDegree_neg]
    have hdeg_neg : (-f₂).natDegree = (-f₁).natDegree := by simp [hdeg]
    have hlc_neg : (-f₂).leadingCoeff = (-f₁).leadingCoeff := by simp [hlc]
    have hdom_neg : ∀ k < (-f₁).natDegree - 1,
        ((tschirnhausRem (-f₂)).coeff k).natAbs ≤ ((tschirnhausRem (-f₁)).coeff k).natAbs := by
      intro k hk
      rw [natDegree_neg] at hk
      rw [natAbs_coeff_tschirnhausRem_neg f₂ (hdeg ▸ hd) k, natAbs_coeff_tschirnhausRem_neg f₁ hd k]
      exact hrem_dom k hk
    obtain ⟨C, hC, hbound⟩ := this hsep_neg hd_neg hdeg_neg hlc_neg hdom_neg had_neg
    refine ⟨C, hC, fun Y m₁ m₂ N hm₁ hm hm₂ hN => ?_⟩
    have hset : (((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)) =
        (((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        (m₂ : ℤ) ^ 2 * (-f₁).eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * (-f₂).eval (p.2 : ℤ)) := by
      ext ⟨n₁, n₂⟩
      simp only [mem_filter, eval_neg, mul_neg, neg_inj]
    rw [hset, ← natDegree_neg f₁]
    exact hbound Y m₁ m₂ N hm₁ hm hm₂ hN
  -- Main proof for `0 < f₁.leadingCoeff`
  set d := f₁.natDegree
  set ad := f₁.leadingCoeff
  have hd2 : 2 ≤ f₂.natDegree := hdeg ▸ hd
  have had_pos : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set R₁ := tschirnhausRem f₁
  set R₂ := tschirnhausRem f₂
  set g₁ := tschirnhausPoly f₁
  set g₂ := tschirnhausPoly f₂
  set b₁ := f₁.coeff (d - 1)
  set b₂ := f₂.coeff (d - 1)
  set M : ℝ := 1 + ∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|)
  have hM_ge1 : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  set U₀ : ℝ := Real.sqrt (2 * M) + 2 + |(b₁ : ℝ)| + |(b₂ : ℝ)|
  have hU₀_ge2 : 2 ≤ U₀ := by
    have : 0 ≤ Real.sqrt (2 * M) + |(b₁ : ℝ)| + |(b₂ : ℝ)| := by positivity
    dsimp [U₀]; linarith
  set Gmax : ℝ := (M + 1) * U₀ ^ d
  set C₁ : ℝ := 2 * Gmax + 2
  set C₂ : ℝ := M * (1 + (2 : ℝ) ^ d)
  have hC₂_pos : 0 < C₂ := by positivity
  -- Explicit constant independent of `Y, m₁, m₂, N`
  set K_const : ℝ :=
    (d : ℝ) * (C₁ + 4 * C₂ + ((d : ℝ) * (ad : ℝ)) ^ d + |(b₂ : ℝ)| + 3) +
      ((d : ℝ) + 2) * (C₂ + 1) +
      (2 * C₂ * (d : ℝ) * (3 : ℝ) ^ d + 1) + 4
  refine ⟨K_const, by positivity, ?_⟩
  intro Y m₁ m₂ N hm₁ hm hm₂ hN
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hexp : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd_pos]
      exact_mod_cast (by omega : 1 ≤ d)
    exact Real.one_le_rpow hN_ge1 hexp
  have hY4_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ 4 := one_le_pow₀ hY_ge1
  -- Reduce `(m₁, m₂)` to coprime `(μ₁, μ₂)` with `1 ≤ μ₁ < μ₂ ≤ m₂ ≤ Y`
  set gcd_m := m₁.gcd m₂
  have hgcd_pos : 0 < gcd_m := Nat.gcd_pos_of_pos_left _ hm₁
  set μ₁ := m₁ / gcd_m
  set μ₂ := m₂ / gcd_m
  have hμ_cop : μ₁.Coprime μ₂ := Nat.coprime_div_gcd_div_gcd hgcd_pos
  have hm₁_eq : gcd_m * μ₁ = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
  have hm₂_eq : gcd_m * μ₂ = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
  have hμ₁_ge1 : 1 ≤ μ₁ :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm₁_eq; omega
  have hμ_lt : μ₁ < μ₂ := by
    by_contra! hge
    exact absurd (hm₂_eq ▸ hm₁_eq ▸ Nat.mul_le_mul_left gcd_m hge) (not_le_of_gt hm)
  have hμ₂_le_Y : μ₂ ≤ Y := (Nat.div_le_self m₂ gcd_m).trans hm₂
  -- Equivalence of collision equation after cancelling `gcd_m²`
  have hcoll_equiv : ∀ n₁ n₂ : ℕ,
      ((m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ)) ↔
        ((μ₂ : ℤ) ^ 2 * g₁.eval (tschirnhausShift f₁ (n₁ : ℤ)) =
          (μ₁ : ℤ) ^ 2 * g₂.eval (tschirnhausShift f₂ (n₂ : ℤ))) := by
    intro n₁ n₂
    have hscale_ne : ((d : ℤ) ^ d * ad ^ (d - 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ had.ne')
    have hgcd_z_ne : ((gcd_m : ℤ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr hgcd_pos.ne')
    have hev₁ := tschirnhausPoly_eval f₁ hd (n₁ : ℤ)
    have hev₂ := tschirnhausPoly_eval f₂ hd2 (n₂ : ℤ)
    rw [hdeg, hlc] at hev₂
    dsimp only [g₁, g₂]
    rw [hev₁, hev₂]
    constructor
    · intro h
      apply mul_left_cancel₀ hgcd_z_ne
      apply mul_right_cancel₀ hscale_ne
      have hm₁_z : (gcd_m : ℤ) * (μ₁ : ℤ) = (m₁ : ℤ) := by exact_mod_cast hm₁_eq
      have hm₂_z : (gcd_m : ℤ) * (μ₂ : ℤ) = (m₂ : ℤ) := by exact_mod_cast hm₂_eq
      calc (gcd_m : ℤ) ^ 2 * ((μ₂ : ℤ) ^ 2 * ((d : ℤ) ^ d * ad ^ (d - 1) * f₁.eval (n₁ : ℤ))) *
              ((d : ℤ) ^ d * ad ^ (d - 1))
          = ((gcd_m : ℤ) * (μ₂ : ℤ)) ^ 2 * f₁.eval (n₁ : ℤ) * ((d : ℤ) ^ d * ad ^ (d - 1)) ^ 2 := by ring
        _ = (m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) * ((d : ℤ) ^ d * ad ^ (d - 1)) ^ 2 := by rw [hm₂_z]
        _ = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) * ((d : ℤ) ^ d * ad ^ (d - 1)) ^ 2 := by rw [h]
        _ = ((gcd_m : ℤ) * (μ₁ : ℤ)) ^ 2 * f₂.eval (n₂ : ℤ) * ((d : ℤ) ^ d * ad ^ (d - 1)) ^ 2 := by rw [hm₁_z]
        _ = (gcd_m : ℤ) ^ 2 * ((μ₁ : ℤ) ^ 2 * ((d : ℤ) ^ d * ad ^ (d - 1) * f₂.eval (n₂ : ℤ))) *
              ((d : ℤ) ^ d * ad ^ (d - 1)) := by ring
    · intro h
      have hm₁_z : (gcd_m : ℤ) * (μ₁ : ℤ) = (m₁ : ℤ) := by exact_mod_cast hm₁_eq
      have hm₂_z : (gcd_m : ℤ) * (μ₂ : ℤ) = (m₂ : ℤ) := by exact_mod_cast hm₂_eq
      have h' : (μ₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (μ₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) := by
        apply mul_left_cancel₀ hscale_ne
        linarith
      calc (m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ)
          = (gcd_m : ℤ) ^ 2 * ((μ₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ)) := by rw [← hm₂_z]; ring
        _ = (gcd_m : ℤ) ^ 2 * ((μ₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ)) := by rw [h']
        _ = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) := by rw [← hm₁_z]; ring
  -- Real remainder and asymptotic ratio bounds on `g₁, g₂`
  have hrem_bound : ∀ u : ℝ, 1 ≤ |u| →
      |((R₁.map (Int.castRingHom ℝ)).eval u)| ≤ M * |u| ^ (d - 2) ∧
      |((R₂.map (Int.castRingHom ℝ)).eval u)| ≤ M * |u| ^ (d - 2) := by
    intro u hu
    rw [tschirnhausRem_eval_real hd u, tschirnhausRem_eval_real hd2 u, hdeg]
    constructor
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ range (d - 1), |((R₁.coeff k : ℝ) * u ^ k)|
          ≤ ∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|) * |u| ^ (d - 2) := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_range] at hk
            rw [abs_mul, abs_pow]
            exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
              (pow_le_pow_right₀ hu (by omega)) (by positivity) (by positivity)
        _ = (∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|)) * |u| ^ (d - 2) := by
            rw [← sum_mul]
        _ ≤ M * |u| ^ (d - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [M]; linarith
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ range (d - 1), |((R₂.coeff k : ℝ) * u ^ k)|
          ≤ ∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|) * |u| ^ (d - 2) := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_range] at hk
            rw [abs_mul, abs_pow]
            exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
              (pow_le_pow_right₀ hu (by omega)) (by positivity) (by positivity)
        _ = (∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|)) * |u| ^ (d - 2) := by
            rw [← sum_mul]
        _ ≤ M * |u| ^ (d - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [M]; linarith
  have hg_sandwich : ∀ u : ℝ, U₀ ≤ u →
      (1 / 2 : ℝ) * u ^ d ≤ ((g₁.map (Int.castRingHom ℝ)).eval u) ∧
      ((g₁.map (Int.castRingHom ℝ)).eval u) ≤ (3 / 2 : ℝ) * u ^ d ∧
      (1 / 2 : ℝ) * u ^ d ≤ ((g₂.map (Int.castRingHom ℝ)).eval u) ∧
      ((g₂.map (Int.castRingHom ℝ)).eval u) ≤ (3 / 2 : ℝ) * u ^ d := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu
    have hu_abs : 1 ≤ |u| := by rw [abs_of_pos hu_pos]; linarith
    obtain ⟨hr₁, hr₂⟩ := hrem_bound u hu_abs
    rw [abs_of_pos hu_pos] at hr₁ hr₂
    have hM_half : M * u ^ (d - 2) ≤ (1 / 2 : ℝ) * u ^ d := by
      have hsq_ge : 2 * M ≤ u ^ 2 := by
        have hsqrt_le : Real.sqrt (2 * M) ≤ u := by
          have : 0 ≤ |(b₁ : ℝ)| + |(b₂ : ℝ)| := by positivity
          dsimp [U₀] at hu; linarith
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hpow_split : u ^ d = u ^ 2 * u ^ (d - 2) := by
        rw [← pow_add, show 2 + (d - 2) = d by omega]
      rw [hpow_split, ← mul_assoc]
      have : M ≤ (1 / 2 : ℝ) * u ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hu_pos.le _)
    rw [tschirnhausPoly_eval_real f₁ u, tschirnhausPoly_eval_real f₂ u, hdeg]
    have h1 := abs_le.mp (hr₁.trans hM_half)
    have h2 := abs_le.mp (hr₂.trans hM_half)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hg₁_small : ∀ u : ℝ, |u| < U₀ → |((g₁.map (Int.castRingHom ℝ)).eval u)| ≤ Gmax := by
    intro u hu
    rw [tschirnhausPoly_eval_real f₁ u, tschirnhausRem_eval_real hd u]
    refine (abs_add_le _ _).trans ?_
    rw [abs_pow]
    have hud : |u| ^ d ≤ U₀ ^ d := pow_le_pow_left₀ (abs_nonneg _) hu.le d
    have hrem_u : |∑ k ∈ range (d - 1), (R₁.coeff k : ℝ) * u ^ k| ≤ M * U₀ ^ d := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ range (d - 1), |((R₁.coeff k : ℝ) * u ^ k)|
          ≤ ∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|) * U₀ ^ d := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_range] at hk
            rw [abs_mul, abs_pow]
            have huk : |u| ^ k ≤ U₀ ^ d :=
              (pow_le_pow_left₀ (abs_nonneg _) hu.le k).trans
                (pow_le_pow_right₀ (by linarith) (by omega))
            exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) huk (by positivity) (by positivity)
        _ = (∑ k ∈ range (d - 1), (|(R₁.coeff k : ℝ)| + |(R₂.coeff k : ℝ)|)) * U₀ ^ d := by
            rw [← sum_mul]
        _ ≤ M * U₀ ^ d := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)
    dsimp [Gmax]
    linarith
  -- Define `α = (μ₁ / μ₂)^{2 / d}`
  set α : ℝ := ((μ₁ : ℝ) / (μ₂ : ℝ)) ^ ((2 : ℝ) / (d : ℝ))
  have hμ₁_pos : (0 : ℝ) < (μ₁ : ℝ) := by exact_mod_cast hμ₁_ge1
  have hμ₂_pos : (0 : ℝ) < (μ₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_pos : 0 < (μ₁ : ℝ) / (μ₂ : ℝ) := div_pos hμ₁_pos hμ₂_pos
  have hfrac_lt : (μ₁ : ℝ) / (μ₂ : ℝ) < 1 := (div_lt_one hμ₂_pos).mpr (by exact_mod_cast hμ_lt)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hfrac_pos _
  have hα_lt : α < 1 := Real.rpow_lt_one hfrac_pos.le hfrac_lt (div_pos two_pos hd_pos)
  have hα_pow : α ^ d = (μ₁ : ℝ) ^ 2 / (μ₂ : ℝ) ^ 2 := by
    dsimp [α]
    rw [← Real.rpow_mul_natCast hfrac_pos.le, div_mul_cancel₀ _ hd_pos.ne',
      Real.rpow_ofNat, div_pow]
  have hα_ge_invY2 : 1 / (Y : ℝ) ^ 2 ≤ α ^ d := by
    rw [hα_pow]
    have h1 : (1 : ℝ) ≤ (μ₁ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hμ₁_ge1)
    have h2 : (μ₂ : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 :=
      pow_le_pow_left₀ hμ₂_pos.le (by exact_mod_cast hμ₂_le_Y) 2
    exact div_le_div₀ (sq_nonneg (μ₁ : ℝ)) h1 (pow_pos hμ₂_pos 2) h2
  have hα_d1_ge : 1 / (Y : ℝ) ^ 2 ≤ α ^ (d - 1) := by
    refine hα_ge_invY2.trans ?_
    have : α ^ d ≤ α ^ (d - 1) := pow_le_pow_of_le_one hα_pos.le hα_lt.le (by omega)
    exact this
  -- Key proximity lemma: for any colliding `(n₁, n₂)` with `n₁ ≥ 1` and `u₂ ≥ C₁ * Y`,
  -- we have `u₁ ≥ U₀` and `|u₁ - α u₂| ≤ C₂ * Y² / u₂`!
  have hprox : ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ →
      (m₂ : ℤ) ^ 2 * f₁.eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ) →
      C₁ * (Y : ℝ) ≤ (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) →
      U₀ ≤ (tschirnhausShift f₁ (n₁ : ℤ) : ℝ) ∧
      |(tschirnhausShift f₁ (n₁ : ℤ) : ℝ) - α * (tschirnhausShift f₂ (n₂ : ℤ) : ℝ)| ≤
        C₂ * (Y : ℝ) ^ 2 / (tschirnhausShift f₂ (n₂ : ℤ) : ℝ) := by
    intro n₁ n₂ hn₁ hcoll hu₂_big
    set u₁ : ℝ := (tschirnhausShift f₁ (n₁ : ℤ) : ℝ)
    set u₂ : ℝ := (tschirnhausShift f₂ (n₂ : ℤ) : ℝ)
    have hGmax_pos : 0 < Gmax := by dsimp [Gmax]; positivity
    have hU₀_le_C₁Y : U₀ ≤ C₁ * (Y : ℝ) := by
      have hU₀_le_Gmax : U₀ ≤ Gmax := by
        have h1 : U₀ ≤ U₀ ^ d := le_self_pow₀ (by linarith) (by omega)
        have h2 : 1 * U₀ ^ d ≤ (M + 1) * U₀ ^ d :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        dsimp [Gmax]; linarith
      have : C₁ * 1 ≤ C₁ * (Y : ℝ) := mul_le_mul_of_nonneg_left hY_ge1 (by dsimp [C₁]; positivity)
      dsimp [C₁] at this ⊢
      linarith
    have hu₂_ge_U₀ : U₀ ≤ u₂ := hU₀_le_C₁Y.trans hu₂_big
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le (by linarith) hu₂_ge_U₀
    have hg_eq : (g₁.map (Int.castRingHom ℝ)).eval u₁ =
        α ^ d * (g₂.map (Int.castRingHom ℝ)).eval u₂ := by
      have hint := (hcoll_equiv n₁ n₂).mp hcoll
      have hreal := congrArg (Int.cast : ℤ → ℝ) hint
      push_cast at hreal
      have h2 : (g₁.map (Int.castRingHom ℝ)).eval u₁ =
          ((g₁.eval (tschirnhausShift f₁ (n₁ : ℤ)) : ℤ) : ℝ) :=
        eval_map_intCast g₁ (tschirnhausShift f₁ (n₁ : ℤ))
      have h3 : (g₂.map (Int.castRingHom ℝ)).eval u₂ =
          ((g₂.eval (tschirnhausShift f₂ (n₂ : ℤ)) : ℤ) : ℝ) :=
        eval_map_intCast g₂ (tschirnhausShift f₂ (n₂ : ℤ))
      rw [h2, h3, hα_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hμ₂_pos.ne')]
      linarith
    -- Show `U₀ ≤ u₁`
    have hu₁_ge_U₀ : U₀ ≤ u₁ := by
      have h_not_small : ¬ |u₁| < U₀ := by
        intro hlt
        have hub := hg₁_small u₁ hlt
        have hg₂_lb := (hg_sandwich u₂ hu₂_ge_U₀).2.2.1
        have hu₂_d_ge : (C₁ * (Y : ℝ)) ^ 2 ≤ u₂ ^ d := by
          calc (C₁ * (Y : ℝ)) ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ (by positivity) hu₂_big 2
            _ ≤ u₂ ^ d := pow_le_pow_right₀ (by linarith) hd
        have hlow : Gmax < (g₁.map (Int.castRingHom ℝ)).eval u₁ := by
          rw [hg_eq]
          calc Gmax < (1 / 2 : ℝ) * C₁ ^ 2 := by
                have hC₁_eq : C₁ = 2 * Gmax + 2 := rfl
                nlinarith only [hC₁_eq, hGmax_pos]
            _ = (1 / (Y : ℝ) ^ 2) * ((1 / 2 : ℝ) * (C₁ * (Y : ℝ)) ^ 2) := by
                field_simp
            _ ≤ α ^ d * ((1 / 2 : ℝ) * u₂ ^ d) :=
                mul_le_mul hα_ge_invY2 (by linarith) (by positivity) (by positivity)
            _ ≤ α ^ d * (g₂.map (Int.castRingHom ℝ)).eval u₂ :=
                mul_le_mul_of_nonneg_left hg₂_lb (by positivity)
        linarith [le_abs_self ((g₁.map (Int.castRingHom ℝ)).eval u₁)]
      push Not at h_not_small
      -- Since `n₁ ≥ 1`, `u₁ = d * ad * n₁ + b₁ ≥ 2 - |b₁| > -U₀`, so `|u₁| ≥ U₀` forces `u₁ ≥ U₀`!
      have hu₁_gt_neg : -U₀ < u₁ := by
        have hshift_cast : u₁ = (d : ℝ) * (ad : ℝ) * (n₁ : ℝ) + (b₁ : ℝ) := by
          dsimp [u₁, tschirnhausShift, d, ad, b₁]
          push_cast; ring
        have hprod_ge2 : (2 : ℝ) ≤ (d : ℝ) * (ad : ℝ) * (n₁ : ℝ) := by
          have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have had_r : (1 : ℝ) ≤ (ad : ℝ) := by exact_mod_cast had
          have hn₁_r : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
          calc (2 : ℝ) = 2 * 1 * 1 := by ring
            _ ≤ (d : ℝ) * (ad : ℝ) * (n₁ : ℝ) := by gcongr
        have hb₁_le := neg_abs_le (b₁ : ℝ)
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * M) + |(b₂ : ℝ)| := by positivity
        dsimp [U₀]
        linarith
      rcases le_or_gt 0 u₁ with h0 | hneg
      · rwa [abs_of_nonneg h0] at h_not_small
      · rw [abs_of_neg hneg] at h_not_small
        linarith
    refine ⟨hu₁_ge_U₀, ?_⟩
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (by linarith) hu₁_ge_U₀
    -- Coarse bound `u₁ ≤ 2 * u₂`
    have hu₁_le_2u₂ : u₁ ≤ 2 * u₂ := by
      have hg₁_lb := (hg_sandwich u₁ hu₁_ge_U₀).1
      have hg₂_lb := (hg_sandwich u₂ hu₂_ge_U₀).2.2.1
      have hg₂_ub := (hg_sandwich u₂ hu₂_ge_U₀).2.2.2
      have hpow_le : u₁ ^ d ≤ (2 * u₂) ^ d := by
        have h1 : (1 / 2 : ℝ) * u₁ ^ d ≤ (3 / 2 : ℝ) * u₂ ^ d := by
          calc (1 / 2 : ℝ) * u₁ ^ d ≤ (g₁.map (Int.castRingHom ℝ)).eval u₁ := hg₁_lb
            _ = α ^ d * (g₂.map (Int.castRingHom ℝ)).eval u₂ := hg_eq
            _ ≤ 1 * ((3 / 2 : ℝ) * u₂ ^ d) :=
                mul_le_mul (pow_le_one₀ hα_pos.le hα_lt.le) hg₂_ub
                  (le_trans (by positivity) hg₂_lb) zero_le_one
            _ = (3 / 2 : ℝ) * u₂ ^ d := one_mul _
        have h2d : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        rw [mul_pow]
        have hu₂d_pos : 0 < u₂ ^ d := pow_pos hu₂_pos d
        calc u₁ ^ d ≤ 3 * u₂ ^ d := by linarith
          _ ≤ 4 * u₂ ^ d := by linarith
          _ ≤ (2 : ℝ) ^ d * u₂ ^ d := mul_le_mul_of_nonneg_right h2d hu₂d_pos.le
      by_contra! hgt
      exact (not_lt_of_ge hpow_le) (pow_lt_pow_left₀ hgt (by positivity) (by omega))
    -- Remainder difference bound `|u₁^d - (α u₂)^d| ≤ C₂ u₂^{d - 2}`
    have hpow_diff : |u₁ ^ d - (α * u₂) ^ d| ≤ C₂ * u₂ ^ (d - 2) := by
      have hrew : u₁ ^ d - (α * u₂) ^ d =
          α ^ d * (R₂.map (Int.castRingHom ℝ)).eval u₂ -
            (R₁.map (Int.castRingHom ℝ)).eval u₁ := by
        rw [tschirnhausPoly_eval_real f₁ u₁, tschirnhausPoly_eval_real f₂ u₂, hdeg, mul_add] at hg_eq
        rw [mul_pow]
        linarith
      rw [hrew]
      obtain ⟨hr₁, _⟩ := hrem_bound u₁ (by rw [abs_of_pos hu₁_pos]; linarith)
      obtain ⟨_, hr₂⟩ := hrem_bound u₂ (by rw [abs_of_pos hu₂_pos]; linarith)
      rw [abs_of_pos hu₁_pos] at hr₁
      rw [abs_of_pos hu₂_pos] at hr₂
      have hu₁_d2 : u₁ ^ (d - 2) ≤ (2 : ℝ) ^ d * u₂ ^ (d - 2) := by
        calc u₁ ^ (d - 2) ≤ (2 * u₂) ^ (d - 2) :=
              pow_le_pow_left₀ hu₁_pos.le hu₁_le_2u₂ _
          _ = (2 : ℝ) ^ (d - 2) * u₂ ^ (d - 2) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ d * u₂ ^ (d - 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      calc |α ^ d * (R₂.map (Int.castRingHom ℝ)).eval u₂ - (R₁.map (Int.castRingHom ℝ)).eval u₁|
          ≤ |α ^ d * (R₂.map (Int.castRingHom ℝ)).eval u₂| + |(R₁.map (Int.castRingHom ℝ)).eval u₁| :=
            abs_sub _ _
        _ ≤ 1 * (M * u₂ ^ (d - 2)) + M * ((2 : ℝ) ^ d * u₂ ^ (d - 2)) := by
            rw [abs_mul, abs_of_pos (pow_pos hα_pos d)]
            exact add_le_add (mul_le_mul (pow_le_one₀ hα_pos.le hα_lt.le) hr₂ (abs_nonneg _) zero_le_one)
              (hr₁.trans (mul_le_mul_of_nonneg_left hu₁_d2 (by positivity)))
        _ = C₂ * u₂ ^ (d - 2) := by dsimp [C₂]; ring
    -- Lower bound `|u₁ - α u₂| * (u₂^{d - 1} / Y²) ≤ |u₁^d - (α u₂)^d|`
    have hpow_lb := pow_sub_pow_ge (by omega : 1 ≤ d) hu₁_pos (mul_pos hα_pos hu₂_pos)
    have hden_lb : (u₂ ^ (d - 1) / (Y : ℝ) ^ 2) ≤ (α * u₂) ^ (d - 1) := by
      rw [mul_pow, div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hα_d1_ge (by positivity)
    have hmain_ineq : |u₁ - α * u₂| * (u₂ ^ (d - 1) / (Y : ℝ) ^ 2) ≤ C₂ * u₂ ^ (d - 2) :=
      (mul_le_mul_of_nonneg_left hden_lb (abs_nonneg _)).trans (hpow_lb.trans hpow_diff)
    rw [le_div_iff₀ hu₂_pos]
    have hpow_u₂ : u₂ ^ (d - 2) * u₂ = u₂ ^ (d - 1) := by
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
    have hu₂_d1_pos : 0 < u₂ ^ (d - 1) := pow_pos hu₂_pos _
    have hmulY : |u₁ - α * u₂| * u₂ ^ (d - 1) ≤ C₂ * (Y : ℝ) ^ 2 * u₂ ^ (d - 2) := by
      have hY2_pos : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
      have := (div_le_iff₀ hY2_pos).mp (by
        calc |u₁ - α * u₂| * u₂ ^ (d - 1) / (Y : ℝ) ^ 2
            = |u₁ - α * u₂| * (u₂ ^ (d - 1) / (Y : ℝ) ^ 2) := by ring
          _ ≤ C₂ * u₂ ^ (d - 2) := hmain_ineq)
      linarith
    apply le_of_mul_le_mul_right _ (pow_pos hu₂_pos (d - 2))
    calc |u₁ - α * u₂| * u₂ * u₂ ^ (d - 2)
        = |u₁ - α * u₂| * (u₂ ^ (d - 2) * u₂) := by ring
      _ = |u₁ - α * u₂| * u₂ ^ (d - 1) := by rw [hpow_u₂]
      _ ≤ C₂ * (Y : ℝ) ^ 2 * u₂ ^ (d - 2) := hmulY
  -- Helper: any subset of `[1, N]²` colliding pairs with `u₂ < W` (`W ≥ 0`) has card `≤ d * (W + |b₂| + 1)`
  let Coll := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
    (m₂ : ℤ) ^ 2 * f₁.eval (p.1 : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (p.2 : ℤ)
  have hsmall_u₂_card : ∀ W : ℝ, 0 ≤ W →
      (#(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) : ℝ) ≤
        (d : ℝ) * (W + |(b₂ : ℝ)| + 1) := by
    intro W hW
    set K_W : ℕ := Nat.floor (W + |(b₂ : ℝ)|) + 1
    have hn₂_le : ∀ p ∈ Coll.filter (fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W),
        p.2 ∈ Icc 1 K_W := by
      intro p hp
      obtain ⟨hcoll_p, hu₂_lt⟩ := mem_filter.mp hp
      have hn₂_ge1 : 1 ≤ p.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hcoll_p).1).2).1
      have hu₂_eq : (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) =
          (d : ℝ) * (ad : ℝ) * (p.2 : ℝ) + (b₂ : ℝ) := by
        dsimp [tschirnhausShift, d, ad, b₂]
        rw [hdeg, hlc]
        push_cast; ring
      have hd_ad_ge1 : (1 : ℝ) ≤ (d : ℝ) * (ad : ℝ) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hd)
        have h2 : (1 : ℝ) ≤ (ad : ℝ) := by exact_mod_cast had
        exact one_le_mul_of_one_le_of_one_le h1 h2
      have hp2_le : (p.2 : ℝ) ≤ W + |(b₂ : ℝ)| := by
        have hb₂_neg := neg_abs_le (b₂ : ℝ)
        have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
        have h1p : (p.2 : ℝ) ≤ (d : ℝ) * (ad : ℝ) * (p.2 : ℝ) :=
          le_mul_of_one_le_left hp2_nn hd_ad_ge1
        linarith
      have hp2_nat : p.2 ≤ K_W :=
        (Nat.le_floor hp2_le).trans (Nat.le_succ _)
      exact mem_Icc.mpr ⟨hn₂_ge1, hp2_nat⟩
    -- Fiber over each `n₂ ∈ Icc 1 K_W` has `≤ d` roots `n₁` of `(m₂^2 : ℤ) * f₁ - C (m₁^2 * f₂(n₂))`
    have hsub_bi : Coll.filter (fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) ⊆
        (Icc 1 K_W).biUnion fun n₂ =>
          ((Icc 1 N).filter fun n₁ : ℕ =>
            ((C ((m₂ : ℤ) ^ 2) * f₁).eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ))).image
              fun n₁ => (n₁, n₂) := by
      rintro ⟨n₁, n₂⟩ hp
      have hn₂_in := hn₂_le (n₁, n₂) hp
      obtain ⟨hcoll_p, _⟩ := mem_filter.mp hp
      obtain ⟨hprod_p, heq_p⟩ := mem_filter.mp hcoll_p
      refine mem_biUnion.mpr ⟨n₂, hn₂_in, mem_image.mpr ⟨n₁, mem_filter.mpr ⟨(mem_product.mp hprod_p).1, ?_⟩, rfl⟩⟩
      simpa [eval_mul, eval_C] using heq_p
    have hdeg_mf₁ : (C ((m₂ : ℤ) ^ 2) * f₁).natDegree = d :=
      natDegree_C_mul (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
    have hcard_nat : #(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) ≤
        K_W * d := by
      refine (card_le_card hsub_bi).trans (card_biUnion_le.trans ?_)
      calc ∑ n₂ ∈ Icc 1 K_W,
              #(((Icc 1 N).filter fun n₁ : ℕ =>
                (C ((m₂ : ℤ) ^ 2) * f₁).eval (n₁ : ℤ) = (m₁ : ℤ) ^ 2 * f₂.eval (n₂ : ℤ)).image
                  fun n₁ => (n₁, n₂))
          ≤ ∑ _n₂ ∈ Icc 1 K_W, d := by
            refine sum_le_sum fun n₂ _ => card_image_le.trans ?_
            rw [← hdeg_mf₁]
            exact poly_fiber_card_le_of_pos_deg (by rw [hdeg_mf₁]; exact Nat.one_le_of_lt hd) _ N
        _ = K_W * d := by simp
    have hKW_le : (K_W : ℝ) ≤ W + |(b₂ : ℝ)| + 1 := by
      dsimp [K_W]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ W + |(b₂ : ℝ)| by positivity)]
    calc (#(Coll.filter fun p : ℕ × ℕ => (tschirnhausShift f₂ (p.2 : ℤ) : ℝ) < W) : ℝ)
        ≤ ((K_W * d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (d : ℝ) * (K_W : ℝ) := by push_cast; ring
      _ ≤ (d : ℝ) * (W + |(b₂ : ℝ)| + 1) := mul_le_mul_of_nonneg_left hKW_le hd_pos.le
  -- Split into Case 1 (`α ∈ ℚ`) vs Case 2 (`α ∉ ℚ`)!
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, Gmax]; positivity
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = α
  · exact two_poly_rational_case_collisions_le hsep₁ hd hdeg hlc had hrem_dom hC₁_pos hC₂_pos rfl
      hY_ge1 hN_rpow_ge1 hμ₁_ge1 hμ_lt hμ₂_le_Y hcoll_equiv
      (fun hn₁ hc hu => (hprox hn₁ hc hu).2) hsmall_u₂_card hrat
  · exact two_poly_irrational_case_collisions_le hd hdeg hlc had hC₁_pos hC₂_pos rfl
      hY_ge1 hN_ge1 hN_rpow_ge1 hμ_cop hμ₁_ge1 hμ_lt hμ₂_le_Y
      (fun hn₁ hc hu => (hprox hn₁ hc hu).2) hsmall_u₂_card hrat
/-- **Cross-sign diagonal collision finiteness (`m₁ = m₂`, `f(n₁) = f(-n₂)`) in the absence of
integer reflection symmetry**:
If `deg f ≥ 2` and `f` has no integer reflection symmetry `f(-X - k) = f(X)` (`k ∈ ℤ`), then there
are only boundedly many pairs `(n₁, n₂) ∈ [1, N]²` satisfying `f(n₁) = f(-n₂)`, uniformly in `N`. -/
theorem cross_sign_diagonal_collisions_finite {f : ℤ[X]}
    (hd : 2 ≤ f.natDegree) (hno_sym : ¬ ∃ k : ℤ, f.comp (-X - C k) = f) :
    ∃ K : ℕ, ∀ N : ℕ,
      #(((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
        f.eval (p.1 : ℤ) = f.eval (-(p.2 : ℤ))) ≤ K := by
  wlog had : 0 < f.leadingCoeff generalizing f
  · have hf0 : f ≠ 0 := by intro h0; simp [h0] at hd
    have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have had_neg : 0 < (-f).leadingCoeff := by rw [leadingCoeff_neg]; omega
    have hd_neg : 2 ≤ (-f).natDegree := by rwa [natDegree_neg]
    have hno_neg : ¬ ∃ k : ℤ, (-f).comp (-X - C k) = -f := by
      rintro ⟨k, hk⟩
      rw [neg_comp, neg_inj] at hk
      exact hno_sym ⟨k, hk⟩
    obtain ⟨K, hK⟩ := this hd_neg hno_neg had_neg
    refine ⟨K, fun N => ?_⟩
    convert hK N using 2
    ext ⟨n₁, n₂⟩
    simp [eval_neg]
  set d := f.natDegree
  set ad := f.leadingCoeff
  set b := f.coeff (d - 1)
  set R := tschirnhausRem f
  set g := tschirnhausPoly f
  rcases Nat.even_or_odd d with heven | hodd
  · set M : ℝ := 1 + 2 * ∑ k ∈ range (d - 1), |(R.coeff k : ℝ)|
    set U₀ : ℝ := Real.sqrt (2 * M) + 2 + 2 * |(b : ℝ)|
    have hU₀_ge2 : 2 ≤ U₀ := by
      have : 0 ≤ Real.sqrt (2 * M) + 2 * |(b : ℝ)| := by positivity
      dsimp [U₀]; linarith
    set C₂ : ℝ := M * (1 + (2 : ℝ) ^ d)
    set W₀ : ℝ := max (2 * (M + 1) * U₀ ^ d + 2) (2 * C₂ + 2)
    set N_cut : ℕ := Nat.floor (W₀ + |(b : ℝ)|) + 2
    refine ⟨N_cut * d + N_cut * d + d, fun N => ?_⟩
    let Bad := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
      f.eval (p.1 : ℤ) = f.eval (-(p.2 : ℤ))
    let Small₁ := Bad.filter fun p => p.1 ≤ N_cut
    let Small₂ := Bad.filter fun p => p.2 ≤ N_cut
    let Large := Bad.filter fun p => N_cut < p.1 ∧ N_cut < p.2
    have hcov : Bad ⊆ Small₁ ∪ Small₂ ∪ Large := by
      intro p hp
      by_cases h1 : p.1 ≤ N_cut
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1⟩))
      · by_cases h2 : p.2 ≤ N_cut
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hp, not_le.mp h1, not_le.mp h2⟩)
    have hf_neg_deg : (f.comp (-X)).natDegree = d := by
      rw [natDegree_comp, show (-X : ℤ[X]).natDegree = 1 by rw [natDegree_neg, natDegree_X], mul_one]
    have hSmall₁_le : #Small₁ ≤ N_cut * d := by
      have hsub : Small₁ ⊆ (Icc 1 N_cut).biUnion fun n₁ =>
          ((Icc 1 N).filter fun n₂ : ℕ => (f.comp (-X)).eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image
            fun n₂ => (n₁, n₂) := by
        rintro ⟨n₁, n₂⟩ hp
        obtain ⟨hbad, hn₁_le⟩ := mem_filter.mp hp
        obtain ⟨hprod, hev⟩ := mem_filter.mp hbad
        refine mem_biUnion.mpr ⟨n₁, mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hprod).1).1, hn₁_le⟩, ?_⟩
        refine mem_image.mpr ⟨n₂, mem_filter.mpr ⟨(mem_product.mp hprod).2, ?_⟩, rfl⟩
        dsimp at hev
        simpa [eval_comp] using hev.symm
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ n₁ ∈ Icc 1 N_cut,
              #(((Icc 1 N).filter fun n₂ : ℕ => (f.comp (-X)).eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image
                fun n₂ => (n₁, n₂))
          ≤ ∑ _n₁ ∈ Icc 1 N_cut, d := by
            refine sum_le_sum fun n₁ _ => card_image_le.trans ?_
            rw [← hf_neg_deg]
            exact poly_fiber_card_le_of_pos_deg (by rw [hf_neg_deg]; exact Nat.one_le_of_lt hd) _ N
        _ = N_cut * d := by simp
    have hSmall₂_le : #Small₂ ≤ N_cut * d := by
      have hsub : Small₂ ⊆ (Icc 1 N_cut).biUnion fun n₂ =>
          ((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (-(n₂ : ℤ))).image
            fun n₁ => (n₁, n₂) := by
        rintro ⟨n₁, n₂⟩ hp
        obtain ⟨hbad, hn₂_le⟩ := mem_filter.mp hp
        obtain ⟨hprod, hev⟩ := mem_filter.mp hbad
        refine mem_biUnion.mpr ⟨n₂, mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hprod).2).1, hn₂_le⟩, ?_⟩
        exact mem_image.mpr ⟨n₁, mem_filter.mpr ⟨(mem_product.mp hprod).1, hev⟩, rfl⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ n₂ ∈ Icc 1 N_cut,
              #(((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (-(n₂ : ℤ))).image
                fun n₁ => (n₁, n₂))
          ≤ ∑ _n₂ ∈ Icc 1 N_cut, d := by
            refine sum_le_sum fun n₂ _ => card_image_le.trans ?_
            exact poly_fiber_card_le_of_pos_deg (Nat.one_le_of_lt hd) _ N
        _ = N_cut * d := by simp
    have hLarge_le : #Large ≤ d := by
      have hrem_le : ∀ u : ℝ, U₀ ≤ u →
          |((R.map (Int.castRingHom ℝ)).eval u)| ≤ M * u ^ (d - 2) ∧
          |((R.map (Int.castRingHom ℝ)).eval (-u))| ≤ M * u ^ (d - 2) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu
        have hu1 : 1 ≤ u := by linarith
        rw [tschirnhausRem_eval_real hd u, tschirnhausRem_eval_real hd (-u)]
        constructor
        · refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k ∈ range (d - 1), |((R.coeff k : ℝ) * u ^ k)|
              ≤ ∑ k ∈ range (d - 1), |(R.coeff k : ℝ)| * u ^ (d - 2) := by
                refine sum_le_sum fun k hk => ?_
                rw [mem_range] at hk
                rw [abs_mul, abs_pow, abs_of_pos hu_pos]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (abs_nonneg _)
            _ = (∑ k ∈ range (d - 1), |(R.coeff k : ℝ)|) * u ^ (d - 2) := (sum_mul ..).symm
            _ ≤ M * u ^ (d - 2) :=
                mul_le_mul_of_nonneg_right
                  (by dsimp [M]; linarith [sum_nonneg fun k (_ : k ∈ range (d - 1)) => abs_nonneg (R.coeff k : ℝ)])
                  (by positivity)
        · refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k ∈ range (d - 1), |((R.coeff k : ℝ) * (-u) ^ k)|
              ≤ ∑ k ∈ range (d - 1), |(R.coeff k : ℝ)| * u ^ (d - 2) := by
                refine sum_le_sum fun k hk => ?_
                rw [mem_range] at hk
                rw [abs_mul, abs_pow, abs_neg, abs_of_pos hu_pos]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (abs_nonneg _)
            _ = (∑ k ∈ range (d - 1), |(R.coeff k : ℝ)|) * u ^ (d - 2) := (sum_mul ..).symm
            _ ≤ M * u ^ (d - 2) :=
                mul_le_mul_of_nonneg_right
                  (by dsimp [M]; linarith [sum_nonneg fun k (_ : k ∈ range (d - 1)) => abs_nonneg (R.coeff k : ℝ)])
                  (by positivity)
      have hu_eq_v : ∀ p ∈ Large,
          (d : ℤ) * ad * (p.1 : ℤ) + b = (d : ℤ) * ad * (p.2 : ℤ) - b := by
        rintro ⟨n₁, n₂⟩ hp
        obtain ⟨hbad, hn₁_gt, hn₂_gt⟩ := mem_filter.mp hp
        obtain ⟨_, hev⟩ := mem_filter.mp hbad
        set u₁_z : ℤ := (d : ℤ) * ad * (n₁ : ℤ) + b
        set v₂_z : ℤ := (d : ℤ) * ad * (n₂ : ℤ) - b
        have hdad_ge2 : (2 : ℝ) ≤ (d : ℝ) * (ad : ℝ) := by
          have h1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have h2 : (1 : ℝ) ≤ (ad : ℝ) := by exact_mod_cast had
          nlinarith
        have hNcut_gt : W₀ + |(b : ℝ)| < (n₁ : ℝ) ∧ W₀ + |(b : ℝ)| < (n₂ : ℝ) := by
          have hfl := Nat.lt_floor_add_one (W₀ + |(b : ℝ)|)
          have h1 : ((N_cut : ℕ) : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁_gt.le
          have h2 : ((N_cut : ℕ) : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂_gt.le
          dsimp [N_cut] at h1 h2
          push_cast at h1 h2 hfl
          exact ⟨by linarith, by linarith⟩
        have hu₁_ge : W₀ ≤ (u₁_z : ℝ) := by
          have hc : (u₁_z : ℝ) = (d : ℝ) * (ad : ℝ) * (n₁ : ℝ) + (b : ℝ) := by
            dsimp [u₁_z]; push_cast; ring
          have hb_neg := neg_abs_le (b : ℝ)
          have hn₁_nn : 0 ≤ W₀ + |(b : ℝ)| := by dsimp [W₀]; positivity
          nlinarith
        have hv₂_ge : W₀ ≤ (v₂_z : ℝ) := by
          have hc : (v₂_z : ℝ) = (d : ℝ) * (ad : ℝ) * (n₂ : ℝ) - (b : ℝ) := by
            dsimp [v₂_z]; push_cast; ring
          have hb_pos := le_abs_self (b : ℝ)
          have hn₂_nn : 0 ≤ W₀ + |(b : ℝ)| := by dsimp [W₀]; positivity
          nlinarith
        have hU₀_le_W₀ : U₀ ≤ W₀ := by
          have h1 : U₀ ≤ U₀ ^ d := le_self_pow₀ (by linarith) (by omega)
          have h2 : 1 ≤ M := le_add_of_nonneg_right (by positivity)
          have h3 : U₀ ≤ 2 * (M + 1) * U₀ ^ d + 2 := by nlinarith
          exact h3.trans (le_max_left _ _)
        have hu₁_U₀ : U₀ ≤ (u₁_z : ℝ) := hU₀_le_W₀.trans hu₁_ge
        have hv₂_U₀ : U₀ ≤ (v₂_z : ℝ) := hU₀_le_W₀.trans hv₂_ge
        have hu₁_pos : 0 < (u₁_z : ℝ) := lt_of_lt_of_le (by linarith) hu₁_U₀
        have hv₂_pos : 0 < (v₂_z : ℝ) := lt_of_lt_of_le (by linarith) hv₂_U₀
        have hg_eq_z : g.eval u₁_z = g.eval (-v₂_z) := by
          have he₁ := tschirnhausPoly_eval f hd (n₁ : ℤ)
          have he₂ := tschirnhausPoly_eval f hd (-(n₂ : ℤ))
          have hsh₁ : tschirnhausShift f (n₁ : ℤ) = u₁_z := rfl
          have hsh₂ : tschirnhausShift f (-(n₂ : ℤ)) = -v₂_z := by
            dsimp [tschirnhausShift, v₂_z, d, ad, b]; ring
          rw [hsh₁] at he₁
          rw [hsh₂] at he₂
          change (tschirnhausPoly f).eval u₁_z = (tschirnhausPoly f).eval (-v₂_z)
          rw [he₁, he₂, hev]
        have hg_eq_r : (g.map (Int.castRingHom ℝ)).eval (u₁_z : ℝ) =
            (g.map (Int.castRingHom ℝ)).eval (-(v₂_z : ℝ)) := by
          have hneg_cast : (-(v₂_z : ℝ)) = ((-v₂_z : ℤ) : ℝ) := by push_cast; rfl
          rw [hneg_cast, eval_map_intCast, eval_map_intCast]
          exact_mod_cast hg_eq_z
        have hneg_pow : (-(v₂_z : ℝ)) ^ d = (v₂_z : ℝ) ^ d := heven.neg_pow (v₂_z : ℝ)
        rw [tschirnhausPoly_eval_real f (u₁_z : ℝ), tschirnhausPoly_eval_real f (-(v₂_z : ℝ)),
          hneg_pow] at hg_eq_r
        have hM_half : ∀ u : ℝ, U₀ ≤ u → M * u ^ (d - 2) ≤ (1 / 2 : ℝ) * u ^ d := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu
          have hsq : 2 * M ≤ u ^ 2 := by
            have h1 : Real.sqrt (2 * M) ≤ u := by dsimp [U₀] at hu; linarith [abs_nonneg (b : ℝ)]
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            rwa [Real.sq_sqrt (by dsimp [M]; positivity)] at this
          rw [show u ^ d = u ^ 2 * u ^ (d - 2) by rw [← pow_add]; congr 1; omega, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu_pos.le _)
        have hr₁ := (hrem_le (u₁_z : ℝ) hu₁_U₀).1
        have hr₂ := (hrem_le (v₂_z : ℝ) hv₂_U₀).2
        have hu₁_le_2v₂ : (u₁_z : ℝ) ≤ 2 * (v₂_z : ℝ) := by
          have h1 := abs_le.mp (hr₁.trans (hM_half _ hu₁_U₀))
          have h2 := abs_le.mp (hr₂.trans (hM_half _ hv₂_U₀))
          have hpow : (u₁_z : ℝ) ^ d ≤ (2 * (v₂_z : ℝ)) ^ d := by
            have : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
              calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
            rw [mul_pow]
            nlinarith [pow_pos hv₂_pos d]
          by_contra! hgt
          exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hgt (by positivity) (by omega))
        have hpow_diff : |(u₁_z : ℝ) ^ d - (v₂_z : ℝ) ^ d| ≤ C₂ * (v₂_z : ℝ) ^ (d - 2) := by
          have hrew : (u₁_z : ℝ) ^ d - (v₂_z : ℝ) ^ d =
              (R.map (Int.castRingHom ℝ)).eval (-(v₂_z : ℝ)) -
                (R.map (Int.castRingHom ℝ)).eval (u₁_z : ℝ) := by linarith
          rw [hrew]
          have hu₁_d2 : (u₁_z : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ d * (v₂_z : ℝ) ^ (d - 2) := by
            calc (u₁_z : ℝ) ^ (d - 2) ≤ (2 * (v₂_z : ℝ)) ^ (d - 2) :=
                  pow_le_pow_left₀ hu₁_pos.le hu₁_le_2v₂ _
              _ = (2 : ℝ) ^ (d - 2) * (v₂_z : ℝ) ^ (d - 2) := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ d * (v₂_z : ℝ) ^ (d - 2) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
          refine (abs_sub _ _).trans ?_
          calc |(R.map (Int.castRingHom ℝ)).eval (-(v₂_z : ℝ))| +
                  |(R.map (Int.castRingHom ℝ)).eval (u₁_z : ℝ)|
              ≤ M * (v₂_z : ℝ) ^ (d - 2) + M * ((2 : ℝ) ^ d * (v₂_z : ℝ) ^ (d - 2)) :=
                add_le_add hr₂ (hr₁.trans (mul_le_mul_of_nonneg_left hu₁_d2 (by dsimp [M]; positivity)))
            _ = C₂ * (v₂_z : ℝ) ^ (d - 2) := by dsimp [C₂]; ring
        have hpow_lb := pow_sub_pow_ge (by omega : 1 ≤ d) hu₁_pos hv₂_pos
        have hprod_le : |(u₁_z : ℝ) - (v₂_z : ℝ)| * (v₂_z : ℝ) ^ (d - 1) ≤
            C₂ * (v₂_z : ℝ) ^ (d - 2) := hpow_lb.trans hpow_diff
        have hdiff_lt1 : |((u₁_z - v₂_z : ℤ) : ℝ)| < 1 := by
          push_cast
          have hv₂_W2 : 2 * C₂ + 2 ≤ (v₂_z : ℝ) := (le_max_right _ _).trans hv₂_ge
          have hpow_v : (v₂_z : ℝ) ^ (d - 2) * (v₂_z : ℝ) = (v₂_z : ℝ) ^ (d - 1) := by
            rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
          have hmul_le : |(u₁_z : ℝ) - (v₂_z : ℝ)| * (v₂_z : ℝ) ≤ C₂ := by
            apply le_of_mul_le_mul_right _ (pow_pos hv₂_pos (d - 2))
            calc |(u₁_z : ℝ) - (v₂_z : ℝ)| * (v₂_z : ℝ) * (v₂_z : ℝ) ^ (d - 2)
                = |(u₁_z : ℝ) - (v₂_z : ℝ)| * (v₂_z : ℝ) ^ (d - 1) := by rw [← hpow_v]; ring
              _ ≤ C₂ * (v₂_z : ℝ) ^ (d - 2) := hprod_le
          have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂, M]; positivity
          have : |(u₁_z : ℝ) - (v₂_z : ℝ)| * (v₂_z : ℝ) < 1 * (v₂_z : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right this hv₂_pos.le
        have habs_nat : (u₁_z - v₂_z).natAbs < 1 := by
          have hcast : |((u₁_z - v₂_z : ℤ) : ℝ)| = ((u₁_z - v₂_z).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hcast] at hdiff_lt1
          exact_mod_cast hdiff_lt1
        exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
      rcases Large.eq_empty_or_nonempty with hL0 | ⟨⟨n₁₀, n₂₀⟩, hp₀⟩
      · rw [hL0]; simp
      set k : ℤ := (n₂₀ : ℤ) - (n₁₀ : ℤ)
      have h2b_eq : 2 * b = (d : ℤ) * ad * k := by
        have h0 := hu_eq_v (n₁₀, n₂₀) hp₀
        dsimp [k]; linarith
      set Δf : ℤ[X] := f - f.comp (-X - C k)
      have hΔf_ne0 : Δf ≠ 0 := by
        intro h0
        exact hno_sym ⟨k, (sub_eq_zero.mp h0).symm⟩
      have hΔf_deg : Δf.natDegree ≤ d := by
        refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
        rw [natDegree_comp]
        have hlin : (-X - C k : ℤ[X]).natDegree ≤ 1 := by
          rw [sub_eq_add_neg, ← map_neg]
          refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
          rw [natDegree_neg, natDegree_X]
        nlinarith
      refine (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 : ℤ))
        (t := Δf.roots.toFinset) ?_ ?_).trans
        (Δf.roots.toFinset_card_le.trans (Δf.card_roots'.trans hΔf_deg))
      · rintro ⟨n₁, n₂⟩ hp
        have heq_p := hu_eq_v (n₁, n₂) hp
        have hmul_ne : (d : ℤ) * ad ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) had.ne'
        have hn₂_rel : (n₂ : ℤ) - (n₁ : ℤ) = k := by
          apply mul_left_cancel₀ hmul_ne
          linarith
        have hneg_n₂ : -(n₂ : ℤ) = -(n₁ : ℤ) - k := by linarith
        obtain ⟨hbad, _⟩ := mem_filter.mp hp
        obtain ⟨_, hev⟩ := mem_filter.mp hbad
        have hroot : Δf.eval (n₁ : ℤ) = 0 := by
          dsimp [Δf]
          rw [eval_sub, eval_comp, eval_sub, eval_neg, eval_X, eval_C, ← hneg_n₂, hev, sub_self]
        exact Multiset.mem_toFinset.mpr ((mem_roots hΔf_ne0).mpr hroot)
      · rintro ⟨n₁, n₂⟩ hp ⟨n₁', n₂'⟩ hp' hn₁_eq
        dsimp at hn₁_eq
        have h1 : n₁ = n₁' := Int.ofNat_inj.mp hn₁_eq
        subst h1
        have heq_p := hu_eq_v (n₁, n₂) hp
        have heq_p' := hu_eq_v (n₁, n₂') hp'
        have hmul_ne : (d : ℤ) * ad ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) had.ne'
        have h2 : n₂ = n₂' := Int.ofNat_inj.mp (mul_left_cancel₀ hmul_ne (by linarith))
        exact Prod.ext rfl h2
    calc #Bad ≤ #(Small₁ ∪ Small₂ ∪ Large) := card_le_card hcov
      _ ≤ #(Small₁ ∪ Small₂) + #Large := card_union_le _ _
      _ ≤ #Small₁ + #Small₂ + #Large := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ N_cut * d + N_cut * d + d := Nat.add_le_add (Nat.add_le_add hSmall₁_le hSmall₂_le) hLarge_le
  · set M_odd : ℝ := 1 + ∑ j ∈ range d, |(f.coeff j : ℝ)|
    set N₀ : ℕ := Nat.ceil M_odd + 2
    refine ⟨N₀ * d + N₀ * d, fun N => ?_⟩
    have hf_pos : ∀ {z : ℤ}, (N₀ : ℝ) ≤ (z : ℝ) → 0 < f.eval z := by
      intro z hz
      suffices hr : (0 : ℝ) < ((f.eval z : ℤ) : ℝ) by exact_mod_cast hr
      have hev := congrArg (Int.cast : ℤ → ℝ) (f.eval_eq_sum_range z)
      push_cast at hev
      rw [hev, sum_range_succ]
      have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by
        have : (2 : ℝ) ≤ (N₀ : ℝ) := by
          dsimp [N₀]; push_cast
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil M_odd)]
        linarith
      have hz_gt_M : M_odd < (z : ℝ) := by
        have h1 : M_odd ≤ (Nat.ceil M_odd : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil M_odd + 2 : ℕ) : ℝ) ≤ (z : ℝ) := hz
        push_cast at h2; linarith
      have hrem_abs : |∑ j ∈ range d, (f.coeff j : ℝ) * (z : ℝ) ^ j| ≤ M_odd * (z : ℝ) ^ (d - 1) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ range d, |((f.coeff j : ℝ) * (z : ℝ) ^ j)|
            ≤ ∑ j ∈ range d, |(f.coeff j : ℝ)| * (z : ℝ) ^ (d - 1) := by
              refine sum_le_sum fun j hj => ?_
              rw [mem_range] at hj
              rw [abs_mul, abs_pow, abs_of_pos (a := (z : ℝ)) (by linarith)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz_ge1 (by omega)) (abs_nonneg _)
          _ = (∑ j ∈ range d, |(f.coeff j : ℝ)|) * (z : ℝ) ^ (d - 1) := (sum_mul ..).symm
          _ ≤ M_odd * (z : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right (by dsimp [M_odd]; linarith) (by positivity)
      have hlead_ge : (z : ℝ) ^ d ≤ (f.coeff d : ℝ) * (z : ℝ) ^ d := by
        have h1 : (1 : ℝ) ≤ (f.coeff d : ℝ) := by exact_mod_cast had
        exact le_mul_of_one_le_left (by positivity) h1
      have hzd_split : (z : ℝ) ^ d = (z : ℝ) * (z : ℝ) ^ (d - 1) := by
        rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
      have hrem_lb : -(M_odd * (z : ℝ) ^ (d - 1)) ≤ ∑ j ∈ range d, (f.coeff j : ℝ) * (z : ℝ) ^ j :=
        (abs_le.mp hrem_abs).1
      have hstrict_z : M_odd * (z : ℝ) ^ (d - 1) < (z : ℝ) ^ d := by
        rw [hzd_split]
        exact mul_lt_mul_of_pos_right hz_gt_M (by positivity)
      linarith
    have hf_neg : ∀ {n₂ : ℕ}, N₀ ≤ n₂ → f.eval (-(n₂ : ℤ)) < 0 := by
      intro n₂ hn₂
      suffices hr : ((f.eval (-(n₂ : ℤ)) : ℤ) : ℝ) < 0 by exact_mod_cast hr
      have hev := congrArg (Int.cast : ℤ → ℝ) (f.eval_eq_sum_range (-(n₂ : ℤ)))
      push_cast at hev
      rw [hev, sum_range_succ, hodd.neg_pow]
      have hn₂_ge1 : (1 : ℝ) ≤ (n₂ : ℝ) := by
        have : 2 ≤ N₀ := by dsimp [N₀]; omega
        exact_mod_cast (by omega : 1 ≤ n₂)
      have hn₂_gt_M : M_odd < (n₂ : ℝ) := by
        have h1 : M_odd ≤ (Nat.ceil M_odd : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil M_odd + 2 : ℕ) : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
        push_cast at h2; linarith
      have hrem_abs : |∑ j ∈ range d, (f.coeff j : ℝ) * (-(n₂ : ℝ)) ^ j| ≤ M_odd * (n₂ : ℝ) ^ (d - 1) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ range d, |((f.coeff j : ℝ) * (-(n₂ : ℝ)) ^ j)|
            ≤ ∑ j ∈ range d, |(f.coeff j : ℝ)| * (n₂ : ℝ) ^ (d - 1) := by
              refine sum_le_sum fun j hj => ?_
              rw [mem_range] at hj
              rw [abs_mul, abs_pow, abs_neg, abs_of_pos (a := (n₂ : ℝ)) (by linarith)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₂_ge1 (by omega)) (abs_nonneg _)
          _ = (∑ j ∈ range d, |(f.coeff j : ℝ)|) * (n₂ : ℝ) ^ (d - 1) := (sum_mul ..).symm
          _ ≤ M_odd * (n₂ : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right (by dsimp [M_odd]; linarith) (by positivity)
      have hlead_le : (f.coeff d : ℝ) * -((n₂ : ℝ) ^ d) ≤ -((n₂ : ℝ) ^ d) := by
        have h1 : (1 : ℝ) ≤ (f.coeff d : ℝ) := by exact_mod_cast had
        nlinarith [pow_pos (by linarith : (0 : ℝ) < (n₂ : ℝ)) d]
      have hzd_split : (n₂ : ℝ) ^ d = (n₂ : ℝ) * (n₂ : ℝ) ^ (d - 1) := by
        rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
      have hrem_ub : ∑ j ∈ range d, (f.coeff j : ℝ) * (-(n₂ : ℝ)) ^ j ≤ M_odd * (n₂ : ℝ) ^ (d - 1) :=
        (abs_le.mp hrem_abs).2
      have hstrict_n₂ : M_odd * (n₂ : ℝ) ^ (d - 1) < (n₂ : ℝ) ^ d := by
        rw [hzd_split]
        exact mul_lt_mul_of_pos_right hn₂_gt_M (by positivity)
      linarith
    let Bad := ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun p : ℕ × ℕ =>
      f.eval (p.1 : ℤ) = f.eval (-(p.2 : ℤ))
    let Small₁ := (Icc 1 N₀).biUnion fun n₁ =>
      ((Icc 1 N).filter fun n₂ : ℕ => (f.comp (-X)).eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image fun n₂ => (n₁, n₂)
    let Small₂ := (Icc 1 N₀).biUnion fun n₂ =>
      ((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (-(n₂ : ℤ))).image fun n₁ => (n₁, n₂)
    have hcov : Bad ⊆ Small₁ ∪ Small₂ := by
      rintro ⟨n₁, n₂⟩ hp
      obtain ⟨hprod, hev⟩ := mem_filter.mp hp
      obtain ⟨hn₁_mem, hn₂_mem⟩ := mem_product.mp hprod
      dsimp at hev
      by_cases h1 : n₁ ≤ N₀
      · refine mem_union_left _ (mem_biUnion.mpr ⟨n₁, mem_Icc.mpr ⟨(mem_Icc.mp hn₁_mem).1, h1⟩, ?_⟩)
        refine mem_image.mpr ⟨n₂, mem_filter.mpr ⟨hn₂_mem, ?_⟩, rfl⟩
        simpa [eval_comp] using hev.symm
      · have h2 : n₂ ≤ N₀ := by
          by_contra! hgt2
          have hp_pos : 0 < f.eval (n₁ : ℤ) := hf_pos (by exact_mod_cast (not_le.mp h1).le)
          have hp_neg : f.eval (-(n₂ : ℤ)) < 0 := hf_neg hgt2.le
          rw [hev] at hp_pos
          omega
        refine mem_union_right _ (mem_biUnion.mpr ⟨n₂, mem_Icc.mpr ⟨(mem_Icc.mp hn₂_mem).1, h2⟩, ?_⟩)
        exact mem_image.mpr ⟨n₁, mem_filter.mpr ⟨hn₁_mem, hev⟩, rfl⟩
    have hf_neg_deg : (f.comp (-X)).natDegree = d := by
      rw [natDegree_comp, show (-X : ℤ[X]).natDegree = 1 by rw [natDegree_neg, natDegree_X], mul_one]
    have hS₁ : #Small₁ ≤ N₀ * d := by
      refine card_biUnion_le.trans ?_
      calc ∑ n₁ ∈ Icc 1 N₀,
              #(((Icc 1 N).filter fun n₂ : ℕ => (f.comp (-X)).eval (n₂ : ℤ) = f.eval (n₁ : ℤ)).image fun n₂ => (n₁, n₂))
          ≤ ∑ _n₁ ∈ Icc 1 N₀, d := by
            refine sum_le_sum fun n₁ _ => card_image_le.trans ?_
            rw [← hf_neg_deg]
            exact poly_fiber_card_le_of_pos_deg (by rw [hf_neg_deg]; exact Nat.one_le_of_lt hd) _ N
        _ = N₀ * d := by simp
    have hS₂ : #Small₂ ≤ N₀ * d := by
      refine card_biUnion_le.trans ?_
      calc ∑ n₂ ∈ Icc 1 N₀,
              #(((Icc 1 N).filter fun n₁ : ℕ => f.eval (n₁ : ℤ) = f.eval (-(n₂ : ℤ))).image fun n₁ => (n₁, n₂))
          ≤ ∑ _n₂ ∈ Icc 1 N₀, d := by
            refine sum_le_sum fun n₂ _ => card_image_le.trans ?_
            exact poly_fiber_card_le_of_pos_deg (Nat.one_le_of_lt hd) _ N
        _ = N₀ * d := by simp
    exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add hS₁ hS₂))

end PolynomialQuadraticFields
