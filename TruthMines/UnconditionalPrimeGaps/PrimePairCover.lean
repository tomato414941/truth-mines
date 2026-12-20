import TruthMines.UnconditionalPrimeGaps.UnconditionalPrimeGap240

/-!
# The cost of destroying all close pairs

The discrepancy of a chosen set can be bounded before an adversarial deletion.
Any two residue classes meet in at most one class modulo the least common
multiple. A second moment over the window then charges the deletion only for
the square root of the number of elements removed.
-/

set_option autoImplicit false

open Classical

namespace TruthMines.UnconditionalPrimeGaps

private lemma lcm_range {X Q q r : ℕ} (hQ : Q * Q ≤ X)
    (hq : q ∈ Finset.Icc 1 Q) (hr : r ∈ Finset.Icc 1 Q) :
    Nat.lcm q r ∈ Finset.Icc 1 X := by
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have hqr : 0 < q * r := Nat.mul_pos hq1 hr1
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)), ?_⟩
  exact (Nat.le_of_dvd hqr (Nat.lcm_dvd (dvd_mul_right q r) (dvd_mul_left r q))).trans
    ((Nat.mul_le_mul hq2 hr2).trans hQ)

private lemma two_residues {X q r : ℕ} (hm : Nat.lcm q r ∈ Finset.Icc 1 X) (a b : ℕ) :
    (∑ n ∈ Finset.Ioc X (2 * X), (if n ≡ a [MOD q] then (1 : ℝ) else 0) *
      (if n ≡ b [MOD r] then (1 : ℝ) else 0)) ≤ 3 * X / (Nat.lcm q r : ℝ) := by
  let S := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q] ∧ n ≡ b [MOD r])
  have hsum : (∑ n ∈ Finset.Ioc X (2 * X), (if n ≡ a [MOD q] then (1 : ℝ) else 0) *
      (if n ≡ b [MOD r] then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    calc
      _ = ∑ n ∈ Finset.Ioc X (2 * X),
          if n ≡ a [MOD q] ∧ n ≡ b [MOD r] then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            split_ifs <;> simp_all only [one_mul, zero_mul] <;> tauto
      _ = _ := by rw [← Finset.sum_filter]; simp [S]
  rw [hsum]
  by_cases hs : S.Nonempty
  · obtain ⟨t, ht⟩ := hs
    obtain ⟨_, htq, htr⟩ := Finset.mem_filter.mp ht
    have hsub : S ⊆ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ t [MOD Nat.lcm q r]) := by
      intro n hn
      obtain ⟨hI, hnq, hnr⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hI, Nat.mod_lcm (hnq.trans htq.symm) (hnr.trans htr.symm)⟩
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h := (abs_le.mp (abs_card_Ioc_modEq_sub_div_le X hm1 t)).2
    have h1 : (1 : ℝ) ≤ (X : ℝ) / (Nat.lcm q r : ℝ) :=
      (one_le_div (by exact_mod_cast hm1 : (0 : ℝ) < (Nat.lcm q r : ℝ))).mpr
        (by exact_mod_cast hm2)
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    rw [mul_div_assoc]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma residue_second_moment {X Q : ℕ} (hX : 1 ≤ X) (hQ : Q * Q ≤ X)
    (a : ℕ → ℕ) :
    (∑ n ∈ Finset.Ioc X (2 * X), (∑ q ∈ Finset.Icc 1 Q,
      if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2) ≤
      3 * X * (1 + Real.log X) ^ 4 := by
  let S := Finset.Icc 1 Q
  let b := fun (q n : ℕ) => if n ≡ a q [MOD q] then (1 : ℝ) else 0
  let m := fun p : ℕ × ℕ => Nat.lcm p.1 p.2
  have hmaps : ∀ p ∈ S ×ˢ S, m p ∈ Finset.Icc 1 X :=
    fun p hp => lcm_range hQ (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  calc
    _ = ∑ p ∈ S ×ˢ S, ∑ n ∈ Finset.Ioc X (2 * X), b p.1 n * b p.2 n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (∑ q ∈ S, b q n) ^ 2 = _
      rw [sq, Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ S ×ˢ S, 3 * (X : ℝ) / (m p : ℝ) :=
      Finset.sum_le_sum fun p hp => two_residues (hmaps p hp) (a p.1) (a p.2)
    _ ≤ 3 * X * ∑ d ∈ Finset.Icc 1 X, ((Nat.divisors d).card : ℝ) ^ 2 / d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      let T := (S ×ˢ S).filter (fun p => m p = d)
      have hsub : T ⊆ d.divisors ×ˢ d.divisors := by
        intro p hp
        have he := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
        refine ⟨⟨?_, hd0⟩, ?_, hd0⟩
        · rw [← he]; exact Nat.dvd_lcm_left _ _
        · rw [← he]; exact Nat.dvd_lcm_right _ _
      have hcard : (T.card : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_product, ← sq] at hc
        exact_mod_cast hc
      calc
        _ = ∑ _ ∈ T, 3 * (X : ℝ) / d := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        _ = (T.card : ℝ) * (3 * X / d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d.divisors.card : ℝ) ^ 2 * (3 * X / d) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_divisors_pow_div_le 2 X).trans
        (pow_le_pow_left₀ (harmonicSum_nonneg X) (harmonicSum_le_one_add_log X hX) 4)

private lemma selection_error_sdiff {X : ℕ} (hX : 1 ≤ X) (q a : ℕ)
    (P D : Finset ℕ) (δ : ℝ) :
    primeSelectionError X q a (P \ D) δ ≤ primeSelectionError X q a P δ +
      Real.log ((2 * X : ℕ) : ℝ) *
        ∑ n ∈ D ∩ Finset.Ioc X (2 * X), if n ≡ a [MOD q] then (1 : ℝ) else 0 := by
  let S := (Finset.Ioc X (2 * X)).filter fun n => n ≡ a [MOD q]
  let f := fun (T : Finset ℕ) (n : ℕ) =>
    ((if n ∈ T then (1 : ℝ) else 0) - δ) * primeLog n
  let L := Real.log ((2 * X : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
  change |∑ n ∈ S, f (P \ D) n| ≤ |∑ n ∈ S, f P n| + L * _
  have he : (∑ n ∈ S, f (P \ D) n) = (∑ n ∈ S, f P n) +
      ∑ n ∈ S, (f (P \ D) n - f P n) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (le_refl _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, if n ∈ D then L else (0 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      have hp : primeLog n ≤ L := primeLog_le_log hn2 (by omega)
      by_cases hd : n ∈ D
      · by_cases hm : n ∈ P
        · simp only [f, Finset.mem_sdiff, hd, not_true, and_false, ↓reduceIte, hm]
          rw [show ((0 : ℝ) - δ) * primeLog n - (1 - δ) * primeLog n = -primeLog n by ring,
            abs_neg, abs_of_nonneg (primeLog_nonneg _)]
          exact hp
        · simpa [f, hm, hd] using hL
      · simp [f, hd]
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      have heq : S.filter (fun n => n ∈ D) =
          (D ∩ Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]) := by
        ext n
        simp only [S, Finset.mem_filter, Finset.mem_inter]
        tauto
      simp only [heq, mul_one]

private lemma discrepancy_after_erasing {X Q : ℕ} (hX : 1 ≤ X) (hQ : Q * Q ≤ X)
    (P D : Finset ℕ) (δ : ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, primeSelectionDiscrepancy X q (P \ D) δ) ≤
      (∑ q ∈ Finset.Icc 1 Q, primeSelectionDiscrepancy X q P δ) +
        Real.log ((2 * X : ℕ) : ℝ) *
          Real.sqrt (D.card * (3 * (X : ℝ) * (1 + Real.log X) ^ 4)) := by
  let S := Finset.Icc 1 Q
  let T := D ∩ Finset.Ioc X (2 * X)
  let L := Real.log ((2 * X : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
  have hres : ∀ q ∈ S, ∃ a : ℕ, primeSelectionDiscrepancy X q (P \ D) δ ≤
      primeSelectionDiscrepancy X q P δ +
        L * ∑ n ∈ T, if n ≡ a [MOD q] then (1 : ℝ) else 0 := by
    intro q hq
    have hq1 := (Finset.mem_Icc.mp hq).1
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' (coprimeResidues_nonempty hq1)
      (fun a => primeSelectionError X q a (P \ D) δ)
    refine ⟨a, ?_⟩
    unfold primeSelectionDiscrepancy
    rw [dite_eq_left hq1, dite_eq_left hq1, he]
    exact (selection_error_sdiff hX q a P D δ).trans (add_le_add
      (Finset.le_sup' (f := fun b => primeSelectionError X q b P δ) ha) (le_refl _))
  choose! a ha using hres
  refine (Finset.sum_le_sum ha).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ hL)
  rw [Finset.sum_comm]
  let b := fun n : ℕ => ∑ q ∈ S, if n ≡ a q [MOD q] then (1 : ℝ) else 0
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) b
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
  have hc : (T.card : ℝ) ≤ D.card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hm : (∑ n ∈ T, b n ^ 2) ≤ ∑ n ∈ Finset.Ioc X (2 * X), b n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul hc
    (hm.trans (residue_second_moment hX hQ a)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)))

/-- With tests through a power at most one half, the cost of deleting D
is uniform in D and in all maximizing residue classes. -/
theorem primeSelectionDiscrepancy_after_erasing {X : ℕ} (hX1 : 1 ≤ X)
    {θ : ℝ} (hθ : θ ≤ 1 / 2) (P D : Finset ℕ) (δ : ℝ) :
    (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q (P \ D) δ) ≤
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) +
        Real.log ((2 * X : ℕ) : ℝ) *
          Real.sqrt (D.card * (3 * (X : ℝ) * (1 + Real.log X) ^ 4)) := by
  let Q := ⌊(X : ℝ) ^ θ⌋₊
  have hle : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ θ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hθ)
  have hsq : (Q : ℝ) * Q ≤ X := by
    rw [← sq]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have hQ : Q * Q ≤ X := by exact_mod_cast hsq
  exact discrepancy_after_erasing hX1 hQ P D δ

/-- For every selection and every further deletion destroying all prime pairs
at distance at most 240, either the original selection has substantial bias in
reduced progressions or the deletion has substantial cardinality. There is no
distribution assumption on the deleted elements. -/
theorem primePairCover240_of_certificate (hCert : Witness49Certificate)
    {θ γ : ℝ} (hθ0 : 1 / 4 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hγ0 : 1 / 2 ≤ γ) (hγ : γ ≤ 1) (hm : 6247 / 12500 ≤ θ * γ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ (P D : Finset ℕ) (δ : ℝ), γ ≤ δ → δ ≤ 1 →
      (∀ p ∈ P \ D, ∀ p' ∈ P \ D, X < p → p < p' → p' ≤ 2 * X →
        Nat.Prime p → Nat.Prime p' → 240 < p' - p) →
      (X : ℝ) / (Real.log (X : ℝ)) ^ selectionLoss 49 <
        (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) +
          Real.log ((2 * X : ℕ) : ℝ) *
            Real.sqrt (D.card * (3 * (X : ℝ) * (1 + Real.log X) ^ 4)) := by
  obtain ⟨N, hw⟩ := discrepancy_of_no_pair_240_of_certificate hCert hθ0 hθ hγ0 hγ hm
  refine ⟨max 1 N, ?_⟩
  intro X hX P D δ hd hd' hn
  have hX1 : 1 ≤ X := by omega
  exact (hw X (by omega) (P \ D) δ hd hd' hn).trans_le
    (primeSelectionDiscrepancy_after_erasing hX1 hθ P D δ)

end TruthMines.UnconditionalPrimeGaps
