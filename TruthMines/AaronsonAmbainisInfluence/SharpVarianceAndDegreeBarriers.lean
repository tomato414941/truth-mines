import TruthMines.AaronsonAmbainisInfluence.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp Variance Exponent (`α ≥ 2`) and Degree-Dependence Barriers

Formalizes the sharp optimality boundaries of the Aaronson–Ambainis bounded-polynomial
influence theorem (`arXiv:2611.09773v1`, §§9.2–9.3):

1. **`degree_one_sharp_influence_bound`**: Every degree-`≤ 1` function `f : Cube n → [-1, 1]`
   satisfies `max_j Inf_j(f) ≥ Var(f)^2`.
2. **`row_cost_degree_one_sharp_bound`**: Every degree-`≤ 1` function `f : Cube n → ℝ` with a
   two-sided row certificate of cost `≤ K` satisfies `K^2 * max_j Inf_j(f) ≥ 4 * Var(f)^2`.
3. **`linear_average_extremal_witness`** & **`variance_exponent_lower_bound`**: The linear average
   `f_n(x) = (1/n) ∑_j x_j` achieves `Var(f_n) = 1/n`, `Inf_j(f_n) = 1/n^2 = Var(f_n)^2`, and
   exact row cost `K = 2`, proving that any universal bound `max_j Inf_j(f) ≥ c * Var(f)^α / d^β`
   with `c > 0` must satisfy `α ≥ 2`.
4. **`majority_degree_dependence_obstruction`**: For `n = 2k + 1`, `Maj_n` has `Var(Maj_n) = 1`
   while `Inf_j(Maj_n)^2 ≤ 1 / (2k + 1)` (via exact central binomial recurrence), proving that
   no degree-independent bound `max_j Inf_j(f) ≥ φ(Var(f))` can hold.
-/

set_option autoImplicit false

namespace TruthMines.AaronsonAmbainisInfluence

open scoped BigOperators

private theorem fourier_degree_one_coeff {n : ℕ} {f : Cube n → ℝ} (hf : HasDegreeAtMost f 1) :
    (∀ S : Finset (Fin n), 1 < S.card → fourierCoeff f S = 0) ∧
    (∀ x, f x = fourierCoeff f ∅ + ∑ j : Fin n, fourierCoeff f {j} * boolSign (x j)) := by
  rcases hf with ⟨c, hdeg, hexp⟩
  have hcoeff : ∀ S, fourierCoeff f S = c S := fourier_expansion_coeff hexp
  refine ⟨fun S hS => by rw [hcoeff S]; exact hdeg S hS, fun x => ?_⟩
  rw [hexp x]
  have hfilter : (∑ S : Finset (Fin n), c S * walsh S x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1), c S * walsh S x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ 1)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬S.card ≤ 1), c S * walsh S x = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hgt : 1 < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
      simp [hdeg S hgt]
    rw [hzero, add_zero]
  rw [hfilter]
  have hsplit : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1) =
      insert ∅ (Finset.univ.image (fun j : Fin n => ({j} : Finset (Fin n)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · left; exact Finset.card_eq_zero.mp h0
      · right
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        exact ⟨j, hj.symm⟩
    · rintro (rfl | ⟨j, rfl⟩) <;> simp
  rw [hsplit, Finset.sum_insert]
  · simp only [walsh_empty, mul_one, hcoeff ∅]
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff {j}]
      simp [walsh]
    · intro a _ b _ hab
      exact Finset.singleton_injective hab
  · simp

private theorem variance_degree_one {n : ℕ} {f : Cube n → ℝ} (hf : HasDegreeAtMost f 1) :
    variance f = ∑ j : Fin n, fourierCoeff f {j} ^ 2 := by
  rcases hf with ⟨c, hdeg, hexp⟩
  rw [parseval_variance hexp]
  have hcoeff : ∀ S, fourierCoeff f S = c S := fourier_expansion_coeff hexp
  have hsub : Finset.univ.erase (∅ : Finset (Fin n)) =
      Finset.univ.image (fun j : Fin n => ({j} : Finset (Fin n))) ∪
      (Finset.univ.filter (fun S : Finset (Fin n) => 1 < S.card)) := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hne
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      by_cases h1 : S.card = 1
      · left
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        exact ⟨j, trivial, hj.symm⟩
      · right
        exact ⟨trivial, Nat.lt_of_le_of_ne hpos (Ne.symm h1)⟩
    · rintro (⟨j, _, rfl⟩ | hgt)
      · exact Finset.singleton_ne_empty j
      · intro rfl; simp at hgt
  rw [hsub, Finset.sum_union]
  · have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 < S.card), c S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by
        rw [hdeg S (Finset.mem_filter.mp hS).2]
        ring
    rw [hzero, add_zero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff {j}]
    · intro a _ b _ hab
      exact Finset.singleton_injective hab
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS1
    obtain ⟨j, rfl⟩ := hS1
    simp at hS2

private theorem inf2_degree_one {n : ℕ} {f : Cube n → ℝ} (hf : HasDegreeAtMost f 1) (j : Fin n) :
    inf2 f j = fourierCoeff f {j} ^ 2 := by
  rcases hf with ⟨c, hdeg, hexp⟩
  rw [inf2_fourier hexp j]
  have hcoeff : ∀ S, fourierCoeff f S = c S := fourier_expansion_coeff hexp
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S) =
      insert {j} (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S ∧ 1 < S.card)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h1 : S.card = 1
      · left
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        subst hk
        simp_all
      · right
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
        exact ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, _⟩)
      · simp
      · exact hj
  rw [hfilt, Finset.sum_insert]
  · have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S ∧ 1 < S.card), c S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by
        rw [hdeg S (Finset.mem_filter.mp hS).2.2]
        ring
    rw [hzero, add_zero, hcoeff {j}]
  · simp

/-- **Sharp Degree-1 Influence Bound** (Turturean 2026, §9.2):
Every degree-`≤ 1` function `f : Cube n → [-1, 1]` satisfies `Var(f)^2 ≤ max_j Inf_j(f)`. -/
theorem degree_one_sharp_influence_bound {n : ℕ} {f : Cube n → ℝ}
    (hf : HasDegreeAtMost f 1) (hbnd : ∀ x, |f x| ≤ 1) :
    variance f ^ 2 ≤ maxInf2 f := by
  obtain ⟨_, hexp⟩ := fourier_degree_one_coeff hf
  let xPlus : Cube n := fun j => decide (0 ≤ fourierCoeff f {j})
  let xMinus : Cube n := fun j => !(decide (0 ≤ fourierCoeff f {j}))
  have hplus : f xPlus = fourierCoeff f ∅ + ∑ j : Fin n, |fourierCoeff f {j}| := by
    rw [hexp xPlus]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ fourierCoeff f {j}
    · simp [xPlus, h, abs_of_nonneg h]
    · have hlt : fourierCoeff f {j} < 0 := lt_of_not_ge h
      simp [xPlus, h, abs_of_neg hlt]
  have hminus : f xMinus = fourierCoeff f ∅ - ∑ j : Fin n, |fourierCoeff f {j}| := by
    rw [hexp xMinus, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ fourierCoeff f {j}
    · simp [xMinus, h, abs_of_nonneg h]
    · have hlt : fourierCoeff f {j} < 0 := lt_of_not_ge h
      simp [xMinus, h, abs_of_neg hlt]
  have hsum_le : ∑ j : Fin n, |fourierCoeff f {j}| ≤ 1 := by
    have h1 := (abs_le.mp (hbnd xPlus)).2
    have h2 := (abs_le.mp (hbnd xMinus)).1
    linarith
  have hvar := variance_degree_one hf
  have hinf : ∀ j : Fin n, fourierCoeff f {j} ^ 2 ≤ maxInf2 f := by
    intro j
    rw [← inf2_degree_one hf j]
    exact inf2_le_maxInf2 f j
  have hpair : ∀ i j : Fin n,
      fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 ≤
        maxInf2 f * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) := by
    intro i j
    have hM_nonneg : 0 ≤ maxInf2 f := le_trans (sq_nonneg _) (hinf i)
    have hprod_sq : (|fourierCoeff f {i}| * |fourierCoeff f {j}|) ^ 2 ≤ maxInf2 f ^ 2 := by
      have hi : fourierCoeff f {i} ^ 2 ≤ maxInf2 f := hinf i
      have hj : fourierCoeff f {j} ^ 2 ≤ maxInf2 f := hinf j
      have heq : (|fourierCoeff f {i}| * |fourierCoeff f {j}|) ^ 2 =
          fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
      rw [heq, sq (maxInf2 f)]
      exact mul_le_mul hi hj (sq_nonneg _) hM_nonneg
    have hprod_le : |fourierCoeff f {i}| * |fourierCoeff f {j}| ≤ maxInf2 f := by
      nlinarith [mul_nonneg (abs_nonneg (fourierCoeff f {i})) (abs_nonneg (fourierCoeff f {j}))]
    have heq2 : fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 =
        (|fourierCoeff f {i}| * |fourierCoeff f {j}|) * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) := by
      rw [← sq_abs (fourierCoeff f {i}), ← sq_abs (fourierCoeff f {j})]
      ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hprod_le
      (mul_nonneg (abs_nonneg (fourierCoeff f {i})) (abs_nonneg (fourierCoeff f {j})))
  rw [hvar, sq, Finset.sum_mul]
  calc
    ∑ i : Fin n, fourierCoeff f {i} ^ 2 * ∑ j : Fin n, fourierCoeff f {j} ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, maxInf2 f * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = maxInf2 f * (∑ j : Fin n, |fourierCoeff f {j}|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ maxInf2 f * 1 ^ 2 := by
          have hM_nonneg : 0 ≤ maxInf2 f := by
            by_cases hn : 0 < n
            · exact le_trans (sq_nonneg _) (hinf ⟨0, hn⟩)
            · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
              subst hn0
              simp [maxInf2]
          have hsq_le : (∑ j : Fin n, |fourierCoeff f {j}|) ^ 2 ≤ 1 ^ 2 := by
            nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (fourierCoeff f {j}))]
          exact mul_le_mul_of_nonneg_left hsq_le hM_nonneg
    _ = maxInf2 f := by ring

/-- **Sharp Degree-1 Row-Cost Bound**:
Every degree-`≤ 1` function `f : Cube n → ℝ` with a row certificate of cost `≤ K` satisfies
`4 * Var(f)^2 ≤ K^2 * max_j Inf_j(f)`. -/
theorem row_cost_degree_one_sharp_bound {n : ℕ} {f : Cube n → ℝ} {K : ℝ}
    {lam : Cube n → Fin n → ℝ} (hf : HasDegreeAtMost f 1) (hrow : IsRowCertificate f K lam) :
    4 * variance f ^ 2 ≤ K ^ 2 * maxInf2 f := by
  by_cases hn : n = 0
  · subst hn
    have hvar0 : variance f = 0 := by
      rw [variance_degree_one hf]
      simp
    simp [hvar0, maxInf2]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨_, hexp⟩ := fourier_degree_one_coeff hf
  rcases hrow with ⟨_, hsum_lam, hdiff_lam⟩
  let x0 : Cube n := fun _ => true
  have hcoord : ∀ j : Fin n, 2 * |fourierCoeff f {j}| ≤ lam x0 j := by
    intro j
    have hstep := hdiff_lam x0 (bitFlip x0 j)
    have hite : (∑ i : Fin n, if x0 i ≠ bitFlip x0 j i then lam x0 i else 0) = lam x0 j := by
      have hfn : (fun i : Fin n => if x0 i ≠ bitFlip x0 j i then lam x0 i else 0) =
          (fun i : Fin n => if i = j then lam x0 i else 0) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hfn, Finset.sum_ite_eq']
      simp
    have hfdiff : |f x0 - f (bitFlip x0 j)| = 2 * |fourierCoeff f {j}| := by
      rw [hexp x0, hexp (bitFlip x0 j)]
      have hsub : (fourierCoeff f ∅ + ∑ i : Fin n, fourierCoeff f {i} * boolSign (x0 i)) -
          (fourierCoeff f ∅ + ∑ i : Fin n, fourierCoeff f {i} * boolSign (bitFlip x0 j i)) =
          2 * (fourierCoeff f {j} * boolSign (x0 j)) := by
        have hsumsub : (∑ i : Fin n, fourierCoeff f {i} * boolSign (x0 i)) -
            (∑ i : Fin n, fourierCoeff f {i} * boolSign (bitFlip x0 j i)) =
            ∑ i : Fin n, (fourierCoeff f {i} * boolSign (x0 i) -
              fourierCoeff f {i} * boolSign (bitFlip x0 j i)) := by
          rw [← Finset.sum_sub_distrib]
        have hsingle : (∑ i : Fin n, (fourierCoeff f {i} * boolSign (x0 i) -
            fourierCoeff f {i} * boolSign (bitFlip x0 j i))) =
            2 * (fourierCoeff f {j} * boolSign (x0 j)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, (fourierCoeff f {i} * boolSign (x0 i) -
              fourierCoeff f {i} * boolSign (bitFlip x0 j i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [bitFlip_other x0 (Finset.ne_of_mem_erase hi)]
            ring
          rw [hrest, add_zero, bitFlip_same, boolSign_not]
          ring
        linarith
      rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hsign : |boolSign (x0 j)| = 1 := by simp [x0, boolSign]
      rw [hsign, mul_one]
    linarith
  have hsum_abs : 2 * ∑ j : Fin n, |fourierCoeff f {j}| ≤ K := by
    calc
      2 * ∑ j : Fin n, |fourierCoeff f {j}|
          = ∑ j : Fin n, 2 * |fourierCoeff f {j}| := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin n, lam x0 j := Finset.sum_le_sum fun j _ => hcoord j
      _ ≤ K := hsum_lam x0
  have hvar := variance_degree_one hf
  have hinf : ∀ j : Fin n, fourierCoeff f {j} ^ 2 ≤ maxInf2 f := by
    intro j
    rw [← inf2_degree_one hf j]
    exact inf2_le_maxInf2 f j
  have hM_nonneg : 0 ≤ maxInf2 f := le_trans (sq_nonneg _) (hinf ⟨0, hnpos⟩)
  have hpair : ∀ i j : Fin n,
      fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 ≤
        maxInf2 f * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) := by
    intro i j
    have hprod_sq : (|fourierCoeff f {i}| * |fourierCoeff f {j}|) ^ 2 ≤ maxInf2 f ^ 2 := by
      have heq : (|fourierCoeff f {i}| * |fourierCoeff f {j}|) ^ 2 =
          fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
      rw [heq, sq (maxInf2 f)]
      exact mul_le_mul (hinf i) (hinf j) (sq_nonneg _) hM_nonneg
    have hprod_le : |fourierCoeff f {i}| * |fourierCoeff f {j}| ≤ maxInf2 f := by
      nlinarith [mul_nonneg (abs_nonneg (fourierCoeff f {i})) (abs_nonneg (fourierCoeff f {j}))]
    have heq2 : fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 =
        (|fourierCoeff f {i}| * |fourierCoeff f {j}|) * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) := by
      rw [← sq_abs (fourierCoeff f {i}), ← sq_abs (fourierCoeff f {j})]
      ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hprod_le
      (mul_nonneg (abs_nonneg (fourierCoeff f {i})) (abs_nonneg (fourierCoeff f {j})))
  have hmain : variance f ^ 2 ≤ maxInf2 f * (∑ j : Fin n, |fourierCoeff f {j}|) ^ 2 := by
    rw [hvar, sq, Finset.sum_mul]
    calc
      ∑ i : Fin n, fourierCoeff f {i} ^ 2 * ∑ j : Fin n, fourierCoeff f {j} ^ 2
          = ∑ i : Fin n, ∑ j : Fin n, fourierCoeff f {i} ^ 2 * fourierCoeff f {j} ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, maxInf2 f * (|fourierCoeff f {i}| * |fourierCoeff f {j}|) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = maxInf2 f * (∑ j : Fin n, |fourierCoeff f {j}|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, |fourierCoeff f {j}| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hK_sq : 4 * (∑ j : Fin n, |fourierCoeff f {j}|) ^ 2 ≤ K ^ 2 := by
    nlinarith
  nlinarith

/-- The linear average function `f_n(x) = (1/n) ∑_j boolSign (x_j)`. -/
noncomputable def linearAvg (n : ℕ) (x : Cube n) : ℝ :=
  (∑ j : Fin n, boolSign (x j)) / (n : ℝ)

theorem linearAvg_hasDegreeOne {n : ℕ} (_hn : 0 < n) : HasDegreeAtMost (linearAvg n) 1 := by
  let c : Finset (Fin n) → ℝ := fun S =>
    if S.card = 1 then (1 : ℝ) / (n : ℝ) else 0
  refine ⟨c, ?_, ?_⟩
  · intro S hS
    have hne : S.card ≠ 1 := by omega
    simp [c, hne]
  · intro x
    have hsplit : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
        Finset.univ.image (fun j : Fin n => ({j} : Finset (Fin n))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        exact ⟨j, hj.symm⟩
      · rintro ⟨j, rfl⟩
        simp
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬S.card = 1),
        c S * walsh S x = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
      simp [c, hne]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card = 1)]
    rw [hzero, add_zero, hsplit, Finset.sum_image]
    · unfold linearAvg
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [c, walsh]
      ring
    · intro a _ b _ hab
      exact Finset.singleton_injective hab

theorem linearAvg_bounded {n : ℕ} (hn : 0 < n) (x : Cube n) : |linearAvg n x| ≤ 1 := by
  unfold linearAvg
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
  calc
    |∑ j : Fin n, boolSign (x j)| ≤ ∑ j : Fin n, |boolSign (x j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          cases x j <;> simp [boolSign]
    _ = (n : ℝ) := by simp

private theorem linearAvg_fourier_singleton {n : ℕ} (_hn : 0 < n) (j : Fin n) :
    fourierCoeff (linearAvg n) {j} = 1 / (n : ℝ) := by
  have hexp2 : ∀ x, linearAvg n x =
      ∑ S : Finset (Fin n), (if S.card = 1 then (1 : ℝ) / (n : ℝ) else 0) * walsh S x := by
    intro x
    have hsplit : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
        Finset.univ.image (fun k : Fin n => ({k} : Finset (Fin n))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        exact ⟨k, hk.symm⟩
      · rintro ⟨k, rfl⟩; simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card = 1)]
    have hz : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬S.card = 1),
        (if S.card = 1 then (1 : ℝ) / (n : ℝ) else 0) * walsh S x = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [(Finset.mem_filter.mp hS).2]
    rw [hz, add_zero, hsplit, Finset.sum_image]
    · unfold linearAvg
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [walsh]; ring
    · intro a _ b _ hab; exact Finset.singleton_injective hab
  rw [fourier_expansion_coeff hexp2 {j}]
  simp

theorem linearAvg_variance {n : ℕ} (hn : 0 < n) :
    variance (linearAvg n) = 1 / (n : ℝ) := by
  rw [variance_degree_one (linearAvg_hasDegreeOne hn)]
  simp_rw [linearAvg_fourier_singleton hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem linearAvg_inf2 {n : ℕ} (hn : 0 < n) (j : Fin n) :
    inf2 (linearAvg n) j = 1 / (n : ℝ) ^ 2 := by
  rw [inf2_degree_one (linearAvg_hasDegreeOne hn) j, linearAvg_fourier_singleton hn j]
  ring

theorem linearAvg_maxInf2 {n : ℕ} (hn : 0 < n) :
    maxInf2 (linearAvg n) = variance (linearAvg n) ^ 2 := by
  unfold maxInf2
  simp only [hn, ↓reduceDIte]
  rw [linearAvg_variance hn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [linearAvg_inf2 hn j]
    ring_nf; rfl
  · refine le_trans ?_ (Finset.le_sup' (fun j => inf2 (linearAvg n) j) (Finset.mem_univ ⟨0, hn⟩))
    rw [linearAvg_inf2 hn ⟨0, hn⟩]
    ring_nf; rfl

theorem linearAvg_rowCertificate {n : ℕ} (hn : 0 < n) :
    IsRowCertificate (linearAvg n) 2 (fun _ _ => 2 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun _ _ => by positivity, fun _ => ?_, fun x y => ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  · unfold linearAvg
    rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
    rw [← Finset.sum_sub_distrib]
    have hterm : |∑ j : Fin n, (boolSign (x j) - boolSign (y j))| ≤
        ∑ j : Fin n, if x j ≠ y j then (2 : ℝ) else 0 := by
      calc
        |∑ j : Fin n, (boolSign (x j) - boolSign (y j))|
            ≤ ∑ j : Fin n, |boolSign (x j) - boolSign (y j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, if x j ≠ y j then (2 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hx : x j <;> cases hy : y j <;> norm_num [boolSign]
    have hdiv : (∑ j : Fin n, if x j ≠ y j then (2 : ℝ) else 0) / (n : ℝ) =
        ∑ j : Fin n, if x j ≠ y j then 2 / (n : ℝ) else 0 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hterm (by positivity)

/-- **Variance Exponent Lower Bound (`α ≥ 2`)** (Turturean 2026, §9.2):
Any universal bound `max_j Inf_j(f) ≥ c * Var(f)^α / d^β` with `c > 0` for all bounded
degree-`≤ d` functions must have `α ≥ 2`. -/
theorem variance_exponent_lower_bound {c α β : ℝ} (hc : 0 < c)
    (huniv : ∀ (n d : ℕ) (_hn : 0 < n) (_hd : 0 < d) (f : Cube n → ℝ),
      HasDegreeAtMost f d → (∀ x, |f x| ≤ 1) →
      c * (variance f) ^ α / (d : ℝ) ^ β ≤ maxInf2 f) :
    2 ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - α := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / c) ^ (1 / (2 - α)))
  let n : ℕ := max N 1
  have hn : 0 < n := by omega
  have hn_real : (1 / c) ^ (1 / (2 - α)) < (n : ℝ) := by
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left N 1
    linarith
  have hbound := huniv n 1 hn zero_lt_one (linearAvg n)
    (linearAvg_hasDegreeOne hn) (linearAvg_bounded hn)
  rw [linearAvg_maxInf2 hn, linearAvg_variance hn] at hbound
  simp only [Nat.cast_one, Real.one_rpow, div_one] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_lt : (1 / c) < (n : ℝ) ^ (2 - α) := by
    have hrhs : ((1 / c) ^ (1 / (2 - α))) ^ (2 - α) = 1 / c := by
      rw [← Real.rpow_mul (by positivity)]
      have hne : 2 - α ≠ 0 := ne_of_gt hpos
      rw [one_div_mul_cancel hne, Real.rpow_one]
    rw [← hrhs]
    exact Real.rpow_lt_rpow (by positivity) hn_real hpos
  have hmul : 1 < c * (n : ℝ) ^ (2 - α) := by
    calc
      1 = c * (1 / c) := by field_simp
      _ < c * (n : ℝ) ^ (2 - α) := mul_lt_mul_of_pos_left hpow_lt hc
  have hinv_eq : (1 / (n : ℝ)) ^ α = (n : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  have hinv_sq : (1 / (n : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (-2 : ℝ) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
    norm_num
  rw [hinv_eq, hinv_sq] at hbound
  have hprod : c * (n : ℝ) ^ (2 - α) ≤ 1 := by
    calc
      c * (n : ℝ) ^ (2 - α) = (c * (n : ℝ) ^ (-α)) * (n : ℝ) ^ (2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]
        ring_nf
      _ ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
        have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hbound h2
      _ = 1 := by
        rw [← Real.rpow_add hn_pos]
        norm_num
  linarith

/-- Odd majority function `Maj_{2k+1} : Cube (2k+1) → {-1, 1}`. -/
def majOdd (k : ℕ) (x : Cube (2 * k + 1)) : ℝ :=
  if k + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card then 1 else -1

private theorem count_true_not {n : ℕ} (x : Cube n) :
    (Finset.univ.filter (fun i => (!x i) = true)).card +
    (Finset.univ.filter (fun i => x i = true)).card = n := by
  have hdisj : Disjoint (Finset.univ.filter (fun i => (!x i) = true))
      (Finset.univ.filter (fun i => x i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi2] at hi1
    simp at hi1
  have hunion : Finset.univ.filter (fun i => (!x i) = true) ∪
      Finset.univ.filter (fun i => x i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

theorem majOdd_neg {k : ℕ} (x : Cube (2 * k + 1)) :
    majOdd k (fun i => !x i) = -majOdd k x := by
  unfold majOdd
  have hsum := count_true_not x
  dsimp only
  split_ifs with h1 h2
  · omega
  · norm_num
  · norm_num
  · omega

theorem majOdd_expectation {k : ℕ} : expectation (majOdd k) = 0 := by
  have hbij : Function.Bijective (fun x : Cube (2 * k + 1) => fun i => !x i) := by
    refine Function.Involutive.bijective fun x => by ext i; simp
  have heq : expectation (fun x => majOdd k (fun i => !x i)) = expectation (majOdd k) := by
    unfold expectation
    congr 1
    exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have hneg : expectation (fun x => majOdd k (fun i => !x i)) = -expectation (majOdd k) := by
    simp only [majOdd_neg]
    have : (fun x : Cube (2 * k + 1) => -majOdd k x) = (fun x => (-1 : ℝ) * majOdd k x) := by
      ext; ring
    rw [this, expectation_smul]
    ring
  linarith

theorem majOdd_variance {k : ℕ} : variance (majOdd k) = 1 := by
  unfold variance
  rw [majOdd_expectation]
  have hsq : (fun x : Cube (2 * k + 1) => (majOdd k x - 0) ^ 2) = fun _ => (1 : ℝ) := by
    ext x
    unfold majOdd
    split_ifs <;> norm_num
  rw [hsq, expectation_const]

private theorem mul_choose_succ_eq (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ (n + 1) (k + 1)]
          have h1 := ih k
          have h2 := ih (k + 1)
          -- Also need (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k) and (k + 2) * C(n + 1, k + 2) = (n + 1) * C(n, k + 1)
          have hsum : (n + 1) * Nat.choose (n + 1) (k + 1) =
              (k + 1) * Nat.choose (n + 1) (k + 1) + (n - k) * Nat.choose (n + 1) (k + 1) := by
            by_cases hk : k ≤ n
            · rw [← add_mul]; congr 1; omega
            · have : Nat.choose (n + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [this]
          -- Simpler: prove (n + 1) * C(n, k) = (k + 1) * C(n + 1, k + 1) directly via C(n+1, k+1) = C(n, k) + C(n, k+1)
          -- Wait: (k + 2) * (C(n+1, k+1) + C(n+1, k+2)) = (k + 1)*C(n+1,k+1) + C(n+1,k+1) + (k+2)*C(n+1,k+2)
          -- = (n+1)*C(n,k) + (n+1)*C(n,k+1) + C(n+1,k+1) = (n+1)*C(n+1,k+1) + C(n+1,k+1) = (n+2)*C(n+1,k+1)!
          have hc : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
            Nat.choose_succ_succ n k
          nlinarith

private theorem choose_central_sq_bound (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * k + 1 : ℝ) ≤ (4 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
      have hm1 : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) m :=
        mul_choose_succ_eq (2 * m + 1) m
      have hm2 : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      have hm3 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) =
          (2 * m + 1) * Nat.choose (2 * m) m :=
        mul_choose_succ_eq (2 * m) m
      have hm : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          2 * (2 * m + 1) * Nat.choose (2 * m) m := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring]
        nlinarith
      have hm_real : (m + 1 : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hineq : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) ≤ (2 * (m : ℝ) + 2) ^ 2 := by nlinarith
      have hstep : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 * (2 * (m + 1 : ℝ) + 1) *
          (2 * (m : ℝ) + 2) ^ 2 =
          (Nat.choose (2 * m) m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) *
            ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) * 16 := by
        have h1 : ((m + 1 : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) ^ 2 =
            (2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) ^ 2 := by rw [hm_real]
        have h2 : (2 * (m : ℝ) + 2) ^ 2 = 4 * (m + 1 : ℝ) ^ 2 := by ring
        rw [h2]
        nlinarith
      have hpow : (4 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (2 * m) * 16 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
        norm_num
      have hnonneg1 : 0 ≤ (Nat.choose (2 * m) m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by positivity
      have hnonneg2 : 0 ≤ (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) := by positivity
      have hmul : (Nat.choose (2 * m) m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) *
          ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) * 16 ≤
          (4 : ℝ) ^ (2 * m) * (2 * (m : ℝ) + 2) ^ 2 * 16 := by
        have ha : (Nat.choose (2 * m) m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) *
            ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) ≤
            (4 : ℝ) ^ (2 * m) * (2 * (m : ℝ) + 2) ^ 2 :=
          mul_le_mul ih hineq hnonneg2 (by positivity)
        linarith
      have hpos2 : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 := by positivity
      have hfinal : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 * (2 * (m + 1 : ℝ) + 1) *
          (2 * (m : ℝ) + 2) ^ 2 ≤ (4 : ℝ) ^ (2 * (m + 1)) * (2 * (m : ℝ) + 2) ^ 2 := by
        rw [hstep, hpow]
        linarith
      have hcanc := le_of_mul_le_mul_right hfinal hpos2
      simpa [Nat.cast_add, Nat.cast_one] using hcanc

private theorem card_cube_eq_choose (k : ℕ) (j : Fin (2 * k + 1)) :
    (Finset.univ.filter (fun x : Cube (2 * k + 1) =>
      majOdd k x ≠ majOdd k (bitFlip x j))).card = 2 * Nat.choose (2 * k) k := by
  let rest : Finset (Fin (2 * k + 1)) := Finset.univ.erase j
  have hrest_card : rest.card = 2 * k := by simp [rest]
  have hpiv : ∀ x : Cube (2 * k + 1),
      (majOdd k x ≠ majOdd k (bitFlip x j)) ↔
        (rest.filter (fun i => x i = true)).card = k := by
    intro x
    have hsplit : (Finset.univ.filter (fun i => x i = true)).card =
        (rest.filter (fun i => x i = true)).card + (if x j = true then 1 else 0) := by
      have hunion : Finset.univ.filter (fun i => x i = true) =
          (if x j = true then {j} else ∅) ∪ rest.filter (fun i => x i = true) := by
        ext i
        by_cases hij : i = j
        · subst hij; cases hx : x i <;> simp [rest, hx]
        · cases x j <;> simp [rest, hij]
      have hdisj : Disjoint (if x j = true then ({j} : Finset (Fin (2 * k + 1))) else ∅)
          (rest.filter (fun i => x i = true)) := by
        split_ifs <;> simp [rest]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp [add_comm]
    have hsplit_flip : (Finset.univ.filter (fun i => bitFlip x j i = true)).card =
        (rest.filter (fun i => x i = true)).card + (if x j = false then 1 else 0) := by
      have hrest_eq : rest.filter (fun i => bitFlip x j i = true) =
          rest.filter (fun i => x i = true) := by
        ext i
        simp only [Finset.mem_filter, rest, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hij, h⟩; exact ⟨hij, by rwa [bitFlip_other x hij] at h⟩
        · rintro ⟨hij, h⟩; exact ⟨hij, by rwa [bitFlip_other x hij]⟩
      have hunion : Finset.univ.filter (fun i => bitFlip x j i = true) =
          (if bitFlip x j j = true then {j} else ∅) ∪ rest.filter (fun i => bitFlip x j i = true) := by
        ext i
        by_cases hij : i = j
        · subst hij; cases hx : x i <;> simp [rest, hx]
        · split_ifs <;> simp [rest, hij]
      have hdisj : Disjoint (if bitFlip x j j = true then ({j} : Finset (Fin (2 * k + 1))) else ∅)
          (rest.filter (fun i => bitFlip x j i = true)) := by
        split_ifs <;> simp [rest]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hrest_eq, bitFlip_same]
      cases x j <;> simp [add_comm]
    unfold majOdd
    cases hx : x j
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, add_zero] at hsplit
      simp only [hx, ↓reduceIte] at hsplit_flip
      rw [hsplit, hsplit_flip]
      split_ifs <;> (try norm_num) <;> omega
    · simp only [hx, ↓reduceIte] at hsplit
      simp only [hx, Bool.true_eq_false, ↓reduceIte, add_zero] at hsplit_flip
      rw [hsplit, hsplit_flip]
      split_ifs <;> (try norm_num) <;> omega
  have hfilter_eq : Finset.univ.filter (fun x : Cube (2 * k + 1) => majOdd k x ≠ majOdd k (bitFlip x j)) =
      Finset.univ.filter (fun x : Cube (2 * k + 1) => (rest.filter (fun i => x i = true)).card = k) := by
    ext x; simp [hpiv x]
  rw [hfilter_eq]
  let e : {x : Cube (2 * k + 1) // (rest.filter (fun i => x i = true)).card = k} ≃
      Bool × {S : Finset (Fin (2 * k + 1)) // S ⊆ rest ∧ S.card = k} :=
    { toFun := fun ⟨x, hx⟩ =>
        (x j, ⟨rest.filter (fun i => x i = true), Finset.filter_subset _ _, hx⟩)
      invFun := fun ⟨b, ⟨S, hSsub, hScard⟩⟩ =>
        ⟨fun i => if i = j then b else decide (i ∈ S), by
          have hfeq : rest.filter (fun i => (if i = j then b else decide (i ∈ S)) = true) = S := by
            ext i
            simp only [Finset.mem_filter, rest, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hij, h⟩
              simp [hij] at h
              exact h
            · intro hi
              have hij : i ≠ j := by
                intro h; subst h; exact (Finset.mem_erase.mp (hSsub hi)).1 rfl
              simp [hij, hi]
          rw [hfeq, hScard]⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, rest]
      right_inv := fun ⟨b, ⟨S, hSsub, hScard⟩⟩ => by
        ext1
        · simp
        · ext i
          simp only [Finset.mem_filter, rest, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hij, h⟩; simp [hij] at h; exact h
          · intro hi
            have hij : i ≠ j := by
              intro h; subst h; exact (Finset.mem_erase.mp (hSsub hi)).1 rfl
            simp [hij, hi] }
  have hcard1 : (Finset.univ.filter (fun x : Cube (2 * k + 1) =>
      (rest.filter (fun i => x i = true)).card = k)).card =
      Fintype.card {x : Cube (2 * k + 1) // (rest.filter (fun i => x i = true)).card = k} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
  have hpowcard : Fintype.card {S : Finset (Fin (2 * k + 1)) // S ⊆ rest ∧ S.card = k} =
      (rest.powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun ⟨S, h1, h2⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨h1, h2⟩⟩,
      fun ⟨S, h⟩ => ⟨S, (Finset.mem_powersetCard.mp h).1, (Finset.mem_powersetCard.mp h).2⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [hpowcard, Finset.card_powersetCard, hrest_card]

theorem majOdd_inf2 {k : ℕ} (j : Fin (2 * k + 1)) :
    inf2 (majOdd k) j = (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  have hterm : ∀ x : Cube (2 * k + 1),
      ((majOdd k x - majOdd k (bitFlip x j)) / 2) ^ 2 =
        if majOdd k x ≠ majOdd k (bitFlip x j) then (1 : ℝ) else 0 := by
    intro x
    unfold majOdd
    by_cases h1 : k + 1 ≤ (Finset.univ.filter (fun i => x i = true)).card <;>
    by_cases h2 : k + 1 ≤ (Finset.univ.filter (fun i => bitFlip x j i = true)).card <;>
    simp [h1, h2] <;> norm_num
  unfold inf2 expectation
  simp_rw [hterm, Finset.sum_boole]
  rw [card_cube_eq_choose k j]
  push_cast
  rw [pow_succ, show (2 : ℝ) ^ (2 * k) * 2 = 2 * (2 : ℝ) ^ (2 * k) by ring]
  have h2 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp

/-- **Degree-Dependence Obstruction** (Turturean 2026, §9.3):
For every `k : ℕ`, `Maj_{2k+1}` has `Var(Maj_{2k+1}) = 1` while
`Inf_j(Maj_{2k+1})^2 ≤ 1 / (2k + 1)` for every coordinate `j`. -/
theorem majority_degree_dependence_obstruction (k : ℕ) :
    variance (majOdd k) = 1 ∧
    ∀ j : Fin (2 * k + 1), inf2 (majOdd k) j ^ 2 ≤ 1 / (2 * k + 1 : ℝ) := by
  refine ⟨majOdd_variance, fun j => ?_⟩
  rw [majOdd_inf2 j, div_pow, ← pow_mul, show 2 * k * 2 = 2 * (2 * k) by ring]
  have h4 : (2 : ℝ) ^ (2 * (2 * k)) = (4 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul] using choose_central_sq_bound k

end TruthMines.AaronsonAmbainisInfluence
