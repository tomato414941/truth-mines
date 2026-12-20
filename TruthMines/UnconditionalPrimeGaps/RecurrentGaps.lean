import TruthMines.UnconditionalPrimeGaps.PrimePairCover

/-!
# Recurrent gaps in selections of the primes

Consider the increasing sequence of primes in S. In arbitrarily large
dyadic windows, S may contain a well distributed selection minus an
arbitrary deletion with a quantitative cost. For each positive a, one
fixed gap in {2a,4a,...,240a} follows unbounded gaps of this sequence.

The first two retained primes in an isolated block are consecutive in
the retained sequence. Uncontrolled additions of ordinary primes to S
cannot put a prime at a forbidden offset in that block.
-/

set_option autoImplicit false

open Filter Classical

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

private lemma first_two_in_block {R : ℕ → Prop} [DecidablePred R] (hInf : {p | R p}.Infinite)
    (hS : ∀ p, R p → Nat.Prime p) {H : Finset ℕ} {n M B : ℕ}
    (hn : Nat.nth R 0 < n)
    (hB : ∀ h ∈ H, h ≤ B)
    (hi : ∀ t : ℕ, n ≤ t + (M + B) → t ≤ n + (M + B) → Nat.Prime t →
      ∃ h ∈ H, t = n + h)
    (hc : 2 ≤ (H.filter (fun h => R (n + h))).card) :
    ∃ i : ℕ, M < Nat.nth R (i+1) - Nat.nth R i ∧
      ∃ h ∈ H, ∃ k ∈ H, h < k ∧ Nat.nth R (i+2) - Nat.nth R (i+1) = k - h := by
  let j := Nat.count R n
  have hj : n ≤ Nat.nth R j := Nat.le_nth_count hInf n
  have hj0 : 0 < j := by
    by_contra! h
    have : Nat.nth R j ≤ Nat.nth R 0 := (Nat.nth_strictMono hInf).monotone h
    omega
  have hprev : Nat.nth R (j-1) < n :=
    Nat.nth_lt_of_lt_count (show j-1 < Nat.count R n from Nat.sub_lt hj0 (by decide))
  have hp : ∀ k, Nat.Prime (Nat.nth R k) := fun k => hS _ (Nat.nth_mem_of_infinite hInf k)
  have hleft : Nat.nth R (j-1) + M < n := by
    by_contra! h
    obtain ⟨v, _, he⟩ := hi _ (by omega : n ≤ Nat.nth R (j-1) + (M+B)) (by omega) (hp _)
    omega
  have between : ∀ u ∈ H, ∀ v ∈ H, u < v → R (n + u) → R (n + v) →
      Nat.nth R (j + 1) ≤ n + B := by
    intro u _ v hv huv hu' hv'
    have hu : Nat.nth R j ≤ n + u := by
      rw [← Nat.nth_count hu']
      exact (Nat.nth_strictMono hInf).monotone (Nat.count_monotone R (by omega : n ≤ n + u))
    have hv'': Nat.nth R (j+1) ≤ n + v :=
      (Nat.nth_add_one_le_iff hInf hv').mpr (show Nat.nth R j < n + v by omega)
    exact hv''.trans (Nat.add_le_add_left (hB v hv) n)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
  have hright : Nat.nth R (j+1) ≤ n + B := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact between u hu v hv h hu' hv'
    · exact between v hv u hu h hv' hu'
  have hlt : Nat.nth R j < Nat.nth R (j+1) := (Nat.nth_strictMono hInf) (by omega)
  obtain ⟨h, hh, he⟩ := hi (Nat.nth R j) (by omega) (by omega) (hp _)
  obtain ⟨k, hk, ke⟩ := hi (Nat.nth R (j+1)) (by omega) (by omega) (hp _)
  refine ⟨j-1, ?_, h, hh, k, hk, by omega, ?_⟩
  · rw [Nat.sub_add_cancel hj0]
    omega
  · rw [Nat.sub_add_cancel hj0, show j-1+2=j+1 by omega]
    omega

/-- A recurrent gap after unbounded preceding gaps in the selected sequence.
Only arbitrarily large windows have to pass the test. In each such window
the reference set, deletion and target fraction may all be chosen anew.
The sequence is indexed from zero. -/
theorem recurrentSelectedGapAfterLongGap_of_certificate (hc : Witness49Certificate)
    {θ γ : ℝ} (hθ0 : 1 / 4 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hγ0 : 1 / 2 ≤ γ) (hγ : γ ≤ 1) (hm : 6247 / 12500 ≤ θ * γ)
    (S : Set ℕ)
    (hwin : ∃ᶠ X : ℕ in atTop, ∃ (P D : Finset ℕ) (δ : ℝ), γ ≤ δ ∧ δ ≤ 1 ∧
      (∀ p ∈ P \ D, X < p → p ≤ 2*X → Nat.Prime p → p ∈ S) ∧
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) +
        Real.log ((2 * X : ℕ) : ℝ) *
          Real.sqrt (D.card * (3 * (X : ℝ) * (1 + Real.log X) ^ 4)) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ selectionLoss 49)
    (a : ℕ) (ha : 0 < a) :
    let p := Nat.nth (fun t => Nat.Prime t ∧ t ∈ S)
    {t | Nat.Prime t ∧ t ∈ S}.Infinite ∧
      ∃ d ∈ Finset.Icc 1 120, ∀ M : ℕ, ∃ i : ℕ,
      M < p (i+1) - p i ∧ p (i+2) - p (i+1) = 2 * a * d := by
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
  let R := fun t => Nat.Prime t ∧ t ∈ S
  have hinf : {p | R p}.Infinite := by
    obtain ⟨N, cover⟩ := primePairCover240_of_certificate hc hθ0 hθ hγ0 hγ hm
    refine Set.infinite_iff_exists_gt.mpr ?_
    intro B
    obtain ⟨X, hX, P, D, δ, hδ, hδ', hsub, hcost⟩ :=
      (Filter.frequently_atTop.mp hwin) (max N B)
    by_contra! h
    apply (not_lt_of_ge hcost) (cover X (by omega) P D δ hδ hδ' ?_)
    intro p hp q _ hXp hpq hq2 hpr _
    have he := h p (show R p from ⟨hpr, hsub p hp hXp (by omega) hpr⟩)
    omega
  have hs := selectedPrimeTuples49_of_certificate hc hθ0 hθ hγ0 hγ hm H hsize
    (scaled_admissible isAdmissibleTuple_narrowTuple49 a)
  refine ⟨hinf, ?_⟩
  have hfreq : ∃ᶠ M : ℕ in atTop, ∃ d ∈ Finset.Icc 1 120, ∃ i : ℕ,
      M < Nat.nth R (i+1) - Nat.nth R i ∧
        Nat.nth R (i+2) - Nat.nth R (i+1) = 2 * a * d := by
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro M
    obtain ⟨X₀, hX₀⟩ := hs (M + a * 240)
    obtain ⟨X, hX, P, D, δ, hδ, hδ', hsub, hcost⟩ :=
      (Filter.frequently_atTop.mp hwin) (max 1 (max X₀ (Nat.nth R 0)))
    have hD := (primeSelectionDiscrepancy_after_erasing (by omega : 1 ≤ X) hθ P D δ).trans hcost
    obtain ⟨n, hn, hblock, hcard⟩ := hX₀ X (by omega) (fun _ => P \ D)
      (fun _ => δ) (fun _ _ => ⟨hδ, hδ'⟩) (fun _ _ => hD)
    have hnX := (Finset.mem_Ioc.mp hn).1
    have hpair : 2 ≤ (H.filter (fun h => R (n+h))).card := by
      refine hcard.trans (Finset.card_le_card ?_)
      intro h hh
      obtain ⟨hh, ht, hp, hp'⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨hh, hp', hsub _ hp (by omega) ht hp'⟩
    obtain ⟨i, hi, u, hu, v, hv, huv, hg⟩ :=
      first_two_in_block hinf (fun _ h => h.1) (by omega : Nat.nth R 0 < n) hB hblock hpair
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
