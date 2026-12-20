import TruthMines.UnconditionalPrimeGaps.UnconditionalPrimeGap240

/-!
# Recurrent gaps with arbitrarily large preceding gaps

For each positive a one fixed gap in {2a,4a,...,240a} occurs with
unbounded preceding gaps. This is the first intersection of Theorem 3
of Ahmad, *Admissible subsets and recurrent prime gaps with unbounded
preceding gaps*, with 240 in place of 246. The empty neighborhood in
the selection theorem guarantees that the very first two primes of the
isolated block have a difference in the specified set.
-/

set_option autoImplicit false

open Filter

namespace TruthMines.UnconditionalPrimeGaps

/-- Multiplication can only reduce the number of occupied residue classes. -/
private lemma scaled_admissible {H : Finset ℕ} (ha : IsAdmissibleTuple H) (a : ℕ) :
    IsAdmissibleTuple (H.image (a * ·)) := by
  intro q hq
  have hs : ((H.image (a * ·)).image (· % q)) ⊆
      (H.image (· % q)).image (fun r => a * r % q) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨h % q, Finset.mem_image_of_mem _ hh, by simp⟩
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans_lt (ha q hq)

private lemma first_two_in_block {H : Finset ℕ} {n M B : ℕ}
    (hn : nthPrime 0 < n)
    (hB : ∀ h ∈ H, h ≤ B)
    (hi : ∀ t : ℕ, n ≤ t + (M + B) → t ≤ n + (M + B) → Nat.Prime t →
      ∃ h ∈ H, t = n + h)
    (hc : 2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card) :
    ∃ i : ℕ, M < primeGap 1 i ∧ ∃ h ∈ H, ∃ k ∈ H, h < k ∧ primeGap 1 (i+1) = k - h := by
  let j := Nat.count Nat.Prime n
  have hj : n ≤ nthPrime j := Nat.le_nth_count infinite_setOf_prime n
  have hj0 : 0 < j := by
    by_contra! h
    have : nthPrime j ≤ nthPrime 0 := nthPrime_strictMono.monotone h
    omega
  have hprev : nthPrime (j-1) < n :=
    Nat.nth_lt_of_lt_count (show j-1 < Nat.count Nat.Prime n from Nat.sub_lt hj0 (by decide))
  have hp : ∀ k, Nat.Prime (nthPrime k) := Nat.nth_mem_of_infinite infinite_setOf_prime
  have hleft : nthPrime (j-1) + M < n := by
    by_contra! h
    obtain ⟨v, _, he⟩ := hi _ (by omega : n ≤ nthPrime (j-1) + (M+B)) (by omega) (hp _)
    omega
  have between : ∀ u ∈ H, ∀ v ∈ H, u < v → Nat.Prime (n + u) → Nat.Prime (n + v) →
      nthPrime (j + 1) ≤ n + B := by
    intro u _ v hv huv hu' hv'
    have hu : nthPrime j ≤ n + u := by
      rw [← nthPrime_count hu']
      exact nthPrime_strictMono.monotone (Nat.count_monotone Nat.Prime (by omega : n ≤ n + u))
    have hv'': nthPrime (j+1) ≤ n + v :=
      (Nat.nth_add_one_le_iff infinite_setOf_prime hv').mpr (show nthPrime j < n + v by omega)
    exact hv''.trans (Nat.add_le_add_left (hB v hv) n)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
  have hright : nthPrime (j+1) ≤ n + B := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact between u hu v hv h hu' hv'
    · exact between v hv u hu h hv' hu'
  have hlt : nthPrime j < nthPrime (j+1) := nthPrime_strictMono (by omega)
  obtain ⟨h, hh, he⟩ := hi (nthPrime j) (by omega) (by omega) (hp _)
  obtain ⟨k, hk, ke⟩ := hi (nthPrime (j+1)) (by omega) (by omega) (hp _)
  refine ⟨j-1, ?_, h, hh, k, hk, by omega, ?_⟩
  · unfold primeGap
    rw [Nat.sub_add_cancel hj0]
    omega
  · unfold primeGap
    rw [Nat.sub_add_cancel hj0]
    omega

/-- The same positive difference at most 240a, necessarily a multiple
of 2a, recurs immediately after arbitrarily large prime gaps. -/
theorem recurrentGapAfterLongGap_of_certificate (hc : Witness49Certificate)
    (a : ℕ) (ha : 0 < a) :
    ∃ d ∈ Finset.Icc 1 120, ∀ M : ℕ, ∃ i : ℕ,
      M < primeGap 1 i ∧ primeGap 1 (i+1) = 2 * a * d := by
  let H := narrowTuple49.image (a * ·)
  have hsize : H.card = 49 := by
    rw [show H = narrowTuple49.image (a * ·) from rfl,
      Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left ha h)]
    exact card_narrowTuple49
  have hB : ∀ h ∈ H, h ≤ a * 240 := by
    intro h hh
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hh
    exact Nat.mul_le_mul_left a (bounds_narrowTuple49 _ hv).2
  have hEven : ∀ h ∈ narrowTuple49, 2 ∣ h := by decide
  have hs := isolated_of_selectedPrimeTuples (γ := 1) le_rfl
    (selectedPrimeTuples49_of_certificate hc (θ := 6247/12500)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num))
    H hsize (scaled_admissible isAdmissibleTuple_narrowTuple49 a)
  have hfreq : ∃ᶠ M : ℕ in atTop, ∃ d ∈ Finset.Icc 1 120, ∃ i : ℕ,
      M < primeGap 1 i ∧ primeGap 1 (i+1) = 2 * a * d := by
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro M
    obtain ⟨n, hn, hwin, hpair⟩ :=
      (Filter.frequently_atTop.mp (hs (M + a * 240))) (nthPrime 0 + 1)
    obtain ⟨i, hi, u, hu, v, hv, huv, hg⟩ := first_two_in_block hn hB hwin hpair
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hv
    have hlt := Nat.lt_of_mul_lt_mul_left huv
    have hsb := (bounds_narrowTuple49 s hs').2
    have he := Nat.dvd_sub (hEven s hs') (hEven r hr)
    obtain ⟨d, hd⟩ := he
    refine ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, i, hi, ?_⟩
    rw [hg, ← Nat.mul_sub, hd]
    ring
  obtain ⟨d, hd, hd'⟩ := (Filter.frequently_exists_finset _).mp hfreq
  refine ⟨d, hd, ?_⟩
  intro M
  obtain ⟨m, hm, i, hi, hg⟩ := (Filter.frequently_atTop.mp hd') M
  exact ⟨i, hm.trans_lt hi, hg⟩

end TruthMines.UnconditionalPrimeGaps
