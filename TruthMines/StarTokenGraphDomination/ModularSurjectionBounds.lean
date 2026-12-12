import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TruthMines.StarTokenGraphDomination.TypedZeroSumTemplates

/-!
# Modular Surjection Bounds and Vanishing Asymptotic Domination Density for `F_k(S_n)`

For general `k ≥ 5`, every previously published upper bound on the domination number
`γ(F_k(S_n)) = γ(B(n; k - 1, k))` remained bounded away from `0` as a fraction of
`C(n, k - 1)` when `k → ∞`:
* Acosta Troncoso, Hernández-Cruz, and Trujillo-Negrete (*Token graphs of stars*,
  `arXiv:2611.11191v1`, Theorem 4.5, 2026) obtained
  `(1 - (1 / 2) ((k - 2) / (k - 1))^(k - 2) + o(1)) C(n, k - 1) → (1 - 1 / (2 e)) ≈ 0.8161`;
* Fabila-Monroy and Gómez-Galicia (*Domination number of Token Graphs*,
  `arXiv:2509.16448v1`, Section 3, 2025) obtained
  `(1 - 1 / p + 1 / (k + p - 1) + o(1)) C(n, k - 1)` (with `p` the smallest prime
  factor of `k - 1`, improved to `1 / 2 + 1 / (k + 3)` for `k ≡ 1 (mod 4)`), which
  exceeds `1 / 2` for every `k` and approaches `1` along prime `k - 1`;
* Kalinowski and Leck (*Discrete Applied Mathematics* **357**, 2024, Theorem 3)
  obtained asymptotic constants decreasing to `1 - 1 / e ≈ 0.6321` as `k → ∞`,
  posing the gap for `k ≥ 4` as Open Problem 1 (Section 4), while Conjecture 7.3 of
  `arXiv:2611.11191v1` predicts that the true asymptotic density tends to `0` as `k → ∞`.

This module introduces a double-modular part-surjective hypergraph construction on
`Fin m × Fin q` (`2 ≤ m ≤ k`, `q = n / m`), averaging over residue pairs
`(c₀, c) ∈ Fin m × Fin q` where `c₀` tracks the `mod m` part-index weight sum and
`c` tracks the `mod q` within-part coordinate sum. We prove:

1. **Exact all-`n` polynomial double-counting bound**
   (`mul_dominationNumber_tokenGraph_star_surjection_le`) for every `k ≥ 3`,
   `2 ≤ m ≤ k`, and `n : ℕ`.
2. **General asymptotic upper bound**
   (`eventually_dominationNumber_tokenGraph_star_le_surjection`): for every `k ≥ 3`
   and `2 ≤ m ≤ k`,
   `γ(F_k(S_n)) ≤ (1 / m + 1 / k + (m - 1) (1 - 1 / m)^(k - 1) + o(1)) C(n, k - 1)`,
   which strictly improves all prior bounds for every `k ≥ 8` (including
   `10067 / 17496 ≈ 0.5754 < 0.6601` at `k = 8`,
   `3428 / 6561 ≈ 0.5225 < 7 / 12 ≈ 0.5833` at `k = 9`,
   `95533 / 196830 ≈ 0.4854 < 1 / 2 < 0.6536` at `k = 10`, and
   `2 * γ(F_k(S_n)) < C(n, k - 1)` eventually for every `k ≥ 10`).
3. **Vanishing asymptotic domination density as `k → ∞`**
   (`vanishing_asymptotic_domination_density_tokenGraph_star` and its pure-Mathlib
   `Finset` counterpart `exists_star_token_dominating_finset_vanishing_density`):
   `lim_{k → ∞} limsup_{n → ∞} γ(F_k(S_n)) / C(n, k - 1) = 0`.
-/

set_option autoImplicit false

namespace TruthMines.StarTokenGraphDomination

section ModularResidueHelpers

/-- Sum of part indices `∑ p ∈ S, p.1.1` for `S ⊆ Fin m × Fin q`. -/
def partWeightSum {m q : ℕ} (S : Finset (Fin m × Fin q)) : ℕ :=
  ∑ p ∈ S, p.1.1

/-- Unique residue `r ∈ Fin M` satisfying `(r.1 + s) % M = target.1` (`1 ≤ M`). -/
def shiftResidue {M : ℕ} (hM : 1 ≤ M) (target : Fin M) (s : ℕ) : Fin M :=
  ⟨(target.1 + M - s % M) % M, Nat.mod_lt _ (by omega)⟩

lemma add_shiftResidue_mod_eq {M : ℕ} (hM : 1 ≤ M) (target : Fin M) (s : ℕ) :
    ((shiftResidue hM target s).1 + s) % M = target.1 := by
  dsimp [shiftResidue]
  have hs_lt : s % M < M := Nat.mod_lt s (by omega)
  have ht_lt : target.1 < M := target.2
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
  have hsum : target.1 + M - s % M + s % M = target.1 + 1 * M := by omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]

lemma shiftResidue_injective {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    Function.Injective (fun target => shiftResidue hM target s) := by
  intro t₁ t₂ hEq
  dsimp at hEq
  apply Fin.ext
  rw [← add_shiftResidue_mod_eq hM t₁ s, ← add_shiftResidue_mod_eq hM t₂ s, hEq]

/-- Injection `target ↦ shiftResidue hM target s` on `Fin M`. -/
def shiftResidueEmbedding {M : ℕ} (hM : 1 ≤ M) (s : ℕ) : Fin M ↪ Fin M where
  toFun target := shiftResidue hM target s
  inj' := shiftResidue_injective hM s

@[simp]
lemma shiftResidueEmbedding_apply {M : ℕ} (hM : 1 ≤ M) (s : ℕ) (target : Fin M) :
    shiftResidueEmbedding hM s target = shiftResidue hM target s := rfl

lemma add_left_mod_cancel {M : ℕ} {a x y : ℕ} (hx : x < M) (hy : y < M)
    (hEq : (a + x) % M = (a + y) % M) : x = y := by
  have hM : 0 < M := by omega
  have ha : a % M < M := Nat.mod_lt a hM
  have h1 : (a % M + x) % M = (a % M + y) % M := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    exact hEq
  by_cases hlt1 : a % M + x < M
  · rw [Nat.mod_eq_of_lt hlt1] at h1
    by_cases hlt2 : a % M + y < M
    · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
    · have hsub2 : a % M + y - M < M := by omega
      have hmod2 : (a % M + y) % M = a % M + y - M := by
        have hsplit : a % M + y = (a % M + y - M) + 1 * M := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub2]
      rw [hmod2] at h1; omega
  · have hsub1 : a % M + x - M < M := by omega
    have hmod1 : (a % M + x) % M = a % M + x - M := by
      have hsplit : a % M + x = (a % M + x - M) + 1 * M := by omega
      conv_lhs => rw [hsplit]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub1]
    rw [hmod1] at h1
    by_cases hlt2 : a % M + y < M
    · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
    · have hsub2 : a % M + y - M < M := by omega
      have hmod2 : (a % M + y) % M = a % M + y - M := by
        have hsplit : a % M + y = (a % M + y - M) + 1 * M := by omega
        conv_lhs => rw [hsplit]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub2]
      rw [hmod2] at h1; omega

end ModularResidueHelpers

section PartSurjectiveFamilies

/-- `r`-subsets of `Fin m × Fin q` meeting every part `i : Fin m` in at least one vertex. -/
def surjSubsets (m q r : ℕ) : Finset (Finset (Fin m × Fin q)) :=
  ((Finset.univ : Finset (Fin m × Fin q)).powersetCard r).filter
    (fun S => ∀ i : Fin m, 1 ≤ occVec S i)

lemma card_surjSubsets_le (m q r : ℕ) :
    (surjSubsets m q r).card ≤ Nat.choose (m * q) r := by
  have hle : (surjSubsets m q r).card ≤
      ((Finset.univ : Finset (Fin m × Fin q)).powersetCard r).card :=
    Finset.card_filter_le _ _
  simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] using hle

/-- Union-bound lower bound on part-surjective `r`-subsets of `Fin m × Fin q`:
`C(m q, r) ≤ |surjSubsets m q r| + m C((m - 1) q, r)`. -/
theorem choose_le_card_surjSubsets_add (m q r : ℕ) :
    Nat.choose (m * q) r ≤
      (surjSubsets m q r).card + m * Nat.choose ((m - 1) * q) r := by
  let All : Finset (Finset (Fin m × Fin q)) :=
    (Finset.univ : Finset (Fin m × Fin q)).powersetCard r
  let Miss : Fin m → Finset (Finset (Fin m × Fin q)) :=
    fun i => ((Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin q))).powersetCard r
  have hAll_card : All.card = Nat.choose (m * q) r := by
    simp [All, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hMiss_card : ∀ i : Fin m, (Miss i).card = Nat.choose ((m - 1) * q) r := by
    intro i
    dsimp [Miss]
    rw [Finset.card_powersetCard, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hsub : All ⊆ surjSubsets m q r ∪ Finset.univ.biUnion Miss := by
    intro S hS
    by_cases hsurj : ∀ i : Fin m, 1 ≤ occVec S i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hsurj⟩)
    · apply Finset.mem_union_right
      push Not at hsurj
      rcases hsurj with ⟨i₀, hi₀⟩
      refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hS).2⟩
      intro p hp
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
      intro hEq
      have hfib : p.2 ∈ partFiber S i₀ := by
        rw [mem_partFiber, ← hEq]
        exact hp
      have hpos : 1 ≤ occVec S i₀ := Finset.card_pos.mpr ⟨p.2, hfib⟩
      omega
  calc Nat.choose (m * q) r
      = All.card := hAll_card.symm
    _ ≤ (surjSubsets m q r ∪ Finset.univ.biUnion Miss).card := Finset.card_le_card hsub
    _ ≤ (surjSubsets m q r).card + (Finset.univ.biUnion Miss).card := Finset.card_union_le _ _
    _ ≤ (surjSubsets m q r).card + ∑ i : Fin m, (Miss i).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ = (surjSubsets m q r).card + m * Nat.choose ((m - 1) * q) r := by
        simp [hMiss_card]

/-- Part-surjective `k`-subsets of `Fin m × Fin q` with `partWeightSum A % m = c₀.1`
and `coordSum A % q = c.1`. -/
def modDk {m q : ℕ} (k : ℕ) (c₀ : Fin m) (c : Fin q) :
    Finset (Finset (Fin m × Fin q)) :=
  (surjSubsets m q k).filter
    (fun A => partWeightSum A % m = c₀.1 ∧ coordSum A % q = c.1)

/-- Part-surjective `(k - 1)`-subsets `e` of `Fin m × Fin q` with `partWeightSum e % m ≠ c₀.1`
whose unique completing vertex `(shiftResidue hm c₀ (partWeightSum e), shiftResidue hq c (coordSum e))`
does not lie in `e`. -/
def modH {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (k : ℕ) (c₀ : Fin m) (c : Fin q) :
    Finset (Finset (Fin m × Fin q)) :=
  (surjSubsets m q (k - 1)).filter (fun e =>
    partWeightSum e % m ≠ c₀.1 ∧
    (shiftResidue hm c₀ (partWeightSum e), shiftResidue hq c (coordSum e)) ∉ e)

/-- Pointwise domination upper bound for each residue pair `(c₀, c) ∈ Fin m × Fin q`. -/
lemma dominationNumber_add_card_modH_le {m q k n : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hmq : m * q ≤ n)
    (c₀ : Fin m) (c : Fin q) :
    dominationNumber (tokenGraph (starGraph n) k) +
      (modH hm hq k c₀ c).card ≤
      Nat.choose n (k - 1) + (modDk k c₀ c).card := by
  refine dominationNumber_tokenGraph_star_add_le_of_embedded_cover
    hk (gridToFinEmbedding hmq) (modH hm hq k c₀ c) (modDk k c₀ c) ?_ ?_ ?_ ?_
  · intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
  · intro A hA
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
  · -- `K_k^{(k - 1)}`-freeness of `modH`
    intro U hU
    by_cases hsurj : ∀ i : Fin m, 1 ≤ occVec U i
    · let u₀ : Fin m := ⟨partWeightSum U % m, Nat.mod_lt _ hm⟩
      let jstar : Fin m := shiftResidue hm u₀ c₀.1
      have hpos : 0 < (partFiber U jstar).card := hsurj jstar
      rcases Finset.card_pos.mp hpos with ⟨ystar, hystar⟩
      have hvU : (jstar, ystar) ∈ U := mem_partFiber.mp hystar
      refine ⟨(jstar, ystar), hvU, ?_⟩
      intro hmemH
      have hne_c₀ : partWeightSum (U.erase (jstar, ystar)) % m ≠ c₀.1 :=
        (Finset.mem_filter.mp hmemH).2.1
      have hsplit : jstar.1 + partWeightSum (U.erase (jstar, ystar)) = partWeightSum U := by
        dsimp [partWeightSum]
        exact Finset.add_sum_erase U (fun p => p.1.1) hvU
      have hmod1 : (jstar.1 + (partWeightSum (U.erase (jstar, ystar)) % m)) % m =
          (jstar.1 + c₀.1) % m := by
        rw [Nat.add_mod_mod, hsplit]
        exact (add_shiftResidue_mod_eq hm u₀ c₀.1).symm
      have hEq_c₀ : partWeightSum (U.erase (jstar, ystar)) % m = c₀.1 :=
        add_left_mod_cancel (Nat.mod_lt _ hm) c₀.2 hmod1
      exact hne_c₀ hEq_c₀
    · push Not at hsurj
      rcases hsurj with ⟨i₀, hi₀⟩
      have hposU : 0 < U.card := by omega
      rcases Finset.card_pos.mp hposU with ⟨v, hvU⟩
      refine ⟨v, hvU, ?_⟩
      intro hmemH
      have hsurj_er : ∀ i : Fin m, 1 ≤ occVec (U.erase v) i :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hmemH).1).2
      have hsub_fib : partFiber (U.erase v) i₀ ⊆ partFiber U i₀ := by
        intro x hx
        rw [mem_partFiber] at hx ⊢
        exact Finset.mem_of_mem_erase hx
      have hle_occ : occVec (U.erase v) i₀ ≤ occVec U i₀ := Finset.card_le_card hsub_fib
      have := hsurj_er i₀
      omega
  · -- Every `e ∈ modH` is covered by `insert (j, y) e ∈ modDk`
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_surj, -, hnot_e⟩
    rcases Finset.mem_filter.mp he_surj with ⟨he_card_mem, he_occ⟩
    have he_card : e.card = k - 1 := (Finset.mem_powersetCard.mp he_card_mem).2
    let j := shiftResidue hm c₀ (partWeightSum e)
    let y := shiftResidue hq c (coordSum e)
    let A := insert (j, y) e
    refine ⟨A, ?_, Finset.subset_insert _ _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, ?_⟩
      dsimp [A]
      rw [Finset.card_insert_of_notMem hnot_e, he_card]
      omega
    · intro i
      have hsub_fib : partFiber e i ⊆ partFiber A i := by
        intro x hx
        rw [mem_partFiber] at hx ⊢
        exact Finset.mem_insert_of_mem hx
      exact le_trans (he_occ i) (Finset.card_le_card hsub_fib)
    · change (∑ p ∈ insert (j, y) e, p.1.1) % m = c₀.1
      rw [Finset.sum_insert hnot_e]
      exact add_shiftResidue_mod_eq hm c₀ (partWeightSum e)
    · change (∑ p ∈ insert (j, y) e, p.2.1) % q = c.1
      rw [Finset.sum_insert hnot_e]
      exact add_shiftResidue_mod_eq hq c (coordSum e)

/-- Partition identity: summing `|modDk k c₀ c|` over all `(c₀, c) ∈ Fin m × Fin q`
recovers `|surjSubsets m q k|`. -/
lemma sum_card_modDk_eq {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (k : ℕ) :
    ∑ p : Fin m × Fin q, (modDk k p.1 p.2).card = (surjSubsets m q k).card := by
  simp_rw [modDk, Finset.card_filter]
  rw [Finset.sum_comm]
  have hone : ∀ A ∈ surjSubsets m q k,
      (∑ p : Fin m × Fin q,
        if partWeightSum A % m = p.1.1 ∧ coordSum A % q = p.2.1 then 1 else 0) = 1 := by
    intro A _
    let pA : Fin m × Fin q :=
      (⟨partWeightSum A % m, Nat.mod_lt _ hm⟩, ⟨coordSum A % q, Nat.mod_lt _ hq⟩)
    rw [Finset.sum_eq_single pA]
    · simp [pA]
    · intro p _ hpne
      simp only [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact False.elim (hpne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ pA))
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

/-- Double-counting lower bound on `∑_{(c₀, c)} |modH hm hq k c₀ c|`:
every `e ∈ surjSubsets m q (k - 1)` belongs to `modH hm hq k c₀ c` for at least
`(m - 1) q - (k - 2)` residue pairs `(c₀, c)`. -/
lemma mul_le_sum_card_modH_add {m q k : ℕ}
    (hm : 1 ≤ m) (hm2 : 2 ≤ m) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    ((m - 1) * q) * (surjSubsets m q (k - 1)).card ≤
      (∑ p : Fin m × Fin q, (modH hm hq k p.1 p.2).card) +
        (k - 2) * (surjSubsets m q (k - 1)).card := by
  simp_rw [modH, Finset.card_filter]
  rw [Finset.sum_comm]
  -- Pointwise bound for each `e ∈ surjSubsets m q (k - 1)`:
  -- `(m - 1) * q ≤ count(e) + (k - 2)`
  have hpoint : ∀ e ∈ surjSubsets m q (k - 1),
      (m - 1) * q ≤
        (∑ p : Fin m × Fin q,
          if partWeightSum e % m ≠ p.1.1 ∧
            (shiftResidue hm p.1 (partWeightSum e),
              shiftResidue hq p.2 (coordSum e)) ∉ e
          then 1 else 0) + (k - 2) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_card_mem, he_occ⟩
    have he_card : e.card = k - 1 := (Finset.mem_powersetCard.mp he_card_mem).2
    let we : Fin m := ⟨partWeightSum e % m, Nat.mod_lt _ hm⟩
    let C₀ : Finset (Fin m) := Finset.univ.erase we
    have hC₀_card : C₀.card = m - 1 := by
      simp [C₀, Finset.card_erase_of_mem (Finset.mem_univ we)]
    -- Split sum over `Fin m × Fin q` into `c₀` and `c`
    have hprod_sum :
        (∑ p : Fin m × Fin q,
          if partWeightSum e % m ≠ p.1.1 ∧
            (shiftResidue hm p.1 (partWeightSum e),
              shiftResidue hq p.2 (coordSum e)) ∉ e
          then 1 else 0) =
        ∑ c₀ ∈ C₀,
          ((Finset.univ : Finset (Fin q)).filter (fun c =>
            shiftResidue hq c (coordSum e) ∉
              partFiber e (shiftResidue hm c₀ (partWeightSum e)))).card := by
      rw [Fintype.sum_prod_type]
      have hrestrict :
          (∑ c₀ : Fin m, ∑ c : Fin q,
            if partWeightSum e % m ≠ c₀.1 ∧
              (shiftResidue hm c₀ (partWeightSum e),
                shiftResidue hq c (coordSum e)) ∉ e
            then 1 else 0) =
          ∑ c₀ ∈ C₀, ∑ c : Fin q,
            if partWeightSum e % m ≠ c₀.1 ∧
              (shiftResidue hm c₀ (partWeightSum e),
                shiftResidue hq c (coordSum e)) ∉ e
            then 1 else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ C₀) ?_).symm
        intro c₀ _ hc₀Not
        have hc₀Eq : c₀ = we := by
          by_contra hne
          exact hc₀Not (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₀⟩)
        subst hc₀Eq
        simp [we]
      rw [hrestrict]
      refine Finset.sum_congr rfl (fun c₀ hc₀ => ?_)
      have hne_w : partWeightSum e % m ≠ c₀.1 := by
        intro hEq
        exact (Finset.mem_erase.mp hc₀).1 (Fin.ext hEq.symm)
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp [hne_w, mem_partFiber]
    rw [hprod_sum]
    -- For each `c₀ ∈ C₀`, `q ≤ good(c₀).card + occVec e (ψ c₀)`
    let ψ : Fin m ↪ Fin m := shiftResidueEmbedding hm (partWeightSum e)
    let φ : Fin q ↪ Fin q := shiftResidueEmbedding hq (coordSum e)
    have hq_le_c₀ : ∀ c₀ ∈ C₀,
        q ≤ ((Finset.univ : Finset (Fin q)).filter
              (fun c => φ c ∉ partFiber e (ψ c₀))).card +
            occVec e (ψ c₀) := by
      intro c₀ _
      let F := partFiber e (ψ c₀)
      let G := (Finset.univ : Finset (Fin q)).filter (fun c => φ c ∉ F)
      let B := (Finset.univ : Finset (Fin q)).filter (fun c => φ c ∈ F)
      have hpart : B.card + G.card = q := by
        have hdisjBG : Disjoint B G := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hunionBG : B ∪ G = (Finset.univ : Finset (Fin q)) := by
          ext c; by_cases hc : φ c ∈ F <;> simp [B, G, hc]
        rw [← Finset.card_union_of_disjoint hdisjBG, hunionBG, Finset.card_univ, Fintype.card_fin]
      have hB_sub : B.map φ ⊆ F := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨c, hcB, rfl⟩
        exact (Finset.mem_filter.mp hcB).2
      have hB_le : B.card ≤ occVec e (ψ c₀) := by
        rw [← Finset.card_map φ]
        exact Finset.card_le_card hB_sub
      change q ≤ G.card + occVec e (ψ c₀)
      omega
    have hsum_q : (m - 1) * q ≤
        (∑ c₀ ∈ C₀, ((Finset.univ : Finset (Fin q)).filter
          (fun c => φ c ∉ partFiber e (ψ c₀))).card) +
        ∑ c₀ ∈ C₀, occVec e (ψ c₀) := by
      have h1 : ∑ _c₀ ∈ C₀, q ≤
          ∑ c₀ ∈ C₀, (((Finset.univ : Finset (Fin q)).filter
            (fun c => φ c ∉ partFiber e (ψ c₀))).card + occVec e (ψ c₀)) :=
        Finset.sum_le_sum hq_le_c₀
      rw [Finset.sum_const, hC₀_card, smul_eq_mul, Finset.sum_add_distrib] at h1
      exact h1
    -- Finally, `∑ c₀ ∈ C₀, occVec e (ψ c₀) ≤ k - 2` because `0 : Fin m` is not in `C₀.map ψ`!
    let zeroFin : Fin m := ⟨0, hm⟩
    have hmap_sub : C₀.map ψ ⊆ Finset.univ.erase zeroFin := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨c₀, hc₀, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hzero
      have hmod := add_shiftResidue_mod_eq hm c₀ (partWeightSum e)
      have hval0 : (ψ c₀).1 = 0 := congrArg Fin.val hzero
      change (shiftResidue hm c₀ (partWeightSum e)).1 = 0 at hval0
      rw [hval0, zero_add] at hmod
      exact (Finset.mem_erase.mp hc₀).1 (Fin.ext hmod.symm)
    have hocc_sum_le : ∑ c₀ ∈ C₀, occVec e (ψ c₀) ≤ k - 2 := by
      rw [← Finset.sum_map C₀ ψ (occVec e)]
      have hle1 : ∑ j ∈ C₀.map ψ, occVec e j ≤
          ∑ j ∈ Finset.univ.erase zeroFin, occVec e j :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => Nat.zero_le _)
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (occVec e)
        (Finset.mem_univ zeroFin)
      rw [← card_eq_sum_occVec e, he_card] at htot
      have hpos0 : 1 ≤ occVec e zeroFin := he_occ zeroFin
      omega
    exact le_trans hsum_q (Nat.add_le_add_left hocc_sum_le _)
  have hsum_all := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at hsum_all
  linarith

/-- Exact all-`n` polynomial double-counting theorem on `γ(F_k(S_n))` for every
`k ≥ 3`, `2 ≤ m ≤ k`, and `n : ℕ`. -/
theorem mul_dominationNumber_tokenGraph_star_surjection_le
    {k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m) (n : ℕ) :
    (m * (n / m)) * dominationNumber (tokenGraph (starGraph n) k) +
      ((m - 1) * (n / m)) * Nat.choose (m * (n / m)) (k - 1) ≤
      (m * (n / m)) * Nat.choose n (k - 1) +
        Nat.choose (m * (n / m)) k +
        (k - 2) * Nat.choose (m * (n / m)) (k - 1) +
        m * ((m - 1) * (n / m)) * Nat.choose ((m - 1) * (n / m)) (k - 1) := by
  set q := n / m with hq_def
  by_cases hq0 : q = 0
  · rw [hq0, Nat.mul_zero, Nat.zero_mul, Nat.choose_eq_zero_of_lt (by omega : 0 < k - 1),
      Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
    simp
  · have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hm : 1 ≤ m := by omega
    have hmq : m * q ≤ n := Nat.mul_div_le n m
    -- Sum `dominationNumber_add_card_modH_le` over all `p ∈ Finset.univ : Finset (Fin m × Fin q)`
    have hsum_dom :
        ∑ p : Fin m × Fin q,
          (dominationNumber (tokenGraph (starGraph n) k) + (modH hm hq k p.1 p.2).card) ≤
        ∑ p : Fin m × Fin q,
          (Nat.choose n (k - 1) + (modDk k p.1 p.2).card) := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      exact dominationNumber_add_card_modH_le (by omega) hm hq hmq p.1 p.2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, sum_card_modDk_eq hm hq k] at hsum_dom
    have hDk_le : (surjSubsets m q k).card ≤ Nat.choose (m * q) k :=
      card_surjSubsets_le m q k
    have hH_ge := mul_le_sum_card_modH_add (q := q) (k := k) hm hm2 hq (by omega)
    have hsurj_le : (surjSubsets m q (k - 1)).card ≤ Nat.choose (m * q) (k - 1) :=
      card_surjSubsets_le m q (k - 1)
    have hsurj_ge := choose_le_card_surjSubsets_add m q (k - 1)
    have hmul_surj : ((m - 1) * q) * Nat.choose (m * q) (k - 1) ≤
        ((m - 1) * q) * (surjSubsets m q (k - 1)).card +
          m * ((m - 1) * q) * Nat.choose ((m - 1) * q) (k - 1) := by
      have h := Nat.mul_le_mul_left ((m - 1) * q) hsurj_ge
      nlinarith
    have herr_le : (k - 2) * (surjSubsets m q (k - 1)).card ≤
        (k - 2) * Nat.choose (m * q) (k - 1) :=
      Nat.mul_le_mul_left (k - 2) hsurj_le
    linarith

end PartSurjectiveFamilies

section AsymptoticAndVanishingBounds

/-- General asymptotic upper bound from the double-modular surjection construction:
for every `k ≥ 3`, `2 ≤ m ≤ k`, and `ε > 0`, eventually
`γ(F_k(S_n)) ≤ (1 / m + 1 / k + (m - 1) (1 - 1 / m)^(k - 1) + ε) C(n, k - 1)`. -/
theorem eventually_dominationNumber_tokenGraph_star_le_surjection
    {k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) k) : ℝ) ≤
        (1 / (m : ℝ) + 1 / (k : ℝ) +
          ((m - 1 : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) ^ (k - 1) + ε) *
          (Nat.choose n (k - 1) : ℝ) := by
  let d := k - 1
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  let C_err : ℕ :=
    (m - 1) * d * (m + d) * 2 ^ (2 * d - 1) + (k - 2) + (m - 1) * d ^ 2 * 2 ^ d
  obtain ⟨M, hM⟩ := exists_nat_gt ((C_err : ℝ) / ε)
  refine ⟨m * (max (4 * (m + d)) (M + 1)), fun n hn => ?_⟩
  set q := n / m with hq_def
  have hq_max : max (4 * (m + d)) (M + 1) ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm]; exact hn)
  have hq_large : 4 * (m + d) ≤ q := le_trans (le_max_left _ _) hq_max
  have hq_M : M + 1 ≤ q := le_trans (le_max_right _ _) hq_max
  have hmq_le : m * q ≤ n := Nat.mul_div_le n m
  have hn_le : n ≤ m * (q + 1) := by
    have hlt : n < m * (q + 1) := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by omega : 0 < m)]
      dsimp [q]; omega
    exact le_of_lt hlt
  -- Key `ℕ` inequalities before casting to `ℝ`
  have hk_choose : k * Nat.choose (m * q) k ≤ (m * q) * Nat.choose n d := by
    have h1 : Nat.choose (m * q) k * k = Nat.choose (m * q) d * (m * q - d) := by
      have hk_eq : k = d + 1 := by dsimp [d]; omega
      rw [hk_eq]
      exact Nat.choose_succ_right_eq (m * q) d
    calc k * Nat.choose (m * q) k
        = Nat.choose (m * q) k * k := mul_comm _ _
      _ = Nat.choose (m * q) d * (m * q - d) := h1
      _ ≤ Nat.choose n d * (m * q) :=
          Nat.mul_le_mul (Nat.choose_le_choose d hmq_le) (Nat.sub_le (m * q) d)
      _ = (m * q) * Nat.choose n d := mul_comm _ _
  have hmq_gt_2d : 2 * d ≤ m * q := by nlinarith
  have hpow_mq_F : (m * q) ^ d ≤ 2 ^ d * (Nat.factorial d * Nat.choose n d) := by
    have h1 : m * q ≤ 2 * (m * q + 1 - d) := by omega
    calc (m * q) ^ d
        ≤ (2 * (m * q + 1 - d)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ d * (m * q + 1 - d) ^ d := Nat.mul_pow 2 _ d
      _ ≤ 2 ^ d * (Nat.factorial d * Nat.choose (m * q) d) :=
          Nat.mul_le_mul_left _ (pow_sub_le_factorial_mul_choose (m * q) d)
      _ ≤ 2 ^ d * (Nat.factorial d * Nat.choose n d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose d hmq_le))
  have hpow_mq1_F : q * (m * (q + 1)) ^ (d - 1) ≤
      2 ^ (2 * d - 1) * (Nat.factorial d * Nat.choose n d) := by
    have h1 : m * (q + 1) ≤ 2 * (m * q) := by nlinarith
    have hd_split : (2 ^ (d - 1)) * (2 ^ d) = 2 ^ (2 * d - 1) := by
      rw [← pow_add]
      congr 1; omega
    have hmq_pow : q * (m * q) ^ (d - 1) ≤ (m * q) ^ d := by
      have hhd : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hhd, pow_succ']
      exact Nat.mul_le_mul_right _ (by nlinarith : q ≤ m * q)
    calc q * (m * (q + 1)) ^ (d - 1)
        ≤ q * (2 * (m * q)) ^ (d - 1) :=
          Nat.mul_le_mul_left q (Nat.pow_le_pow_left h1 (d - 1))
      _ = 2 ^ (d - 1) * (q * (m * q) ^ (d - 1)) := by
          rw [Nat.mul_pow]; ring
      _ ≤ 2 ^ (d - 1) * (m * q) ^ d := Nat.mul_le_mul_left _ hmq_pow
      _ ≤ 2 ^ (d - 1) * (2 ^ d * (Nat.factorial d * Nat.choose n d)) :=
          Nat.mul_le_mul_left _ hpow_mq_F
      _ = 2 ^ (2 * d - 1) * (Nat.factorial d * Nat.choose n d) := by
          rw [← mul_assoc, hd_split]
  have hF_up_nat : Nat.factorial d * Nat.choose n d ≤ (m * (q + 1)) ^ d :=
    le_trans (factorial_mul_choose_le_pow n d) (Nat.pow_le_pow_left hn_le d)
  have hFmq_lo_nat : (m * q - d) ^ d ≤ Nat.factorial d * Nat.choose (m * q) d := by
    refine le_trans (Nat.pow_le_pow_left (by omega : m * q - d ≤ m * q + 1 - d) d) ?_
    exact pow_sub_le_factorial_mul_choose (m * q) d
  have hFmq_le_F_nat : Nat.choose (m * q) d ≤ Nat.choose n d :=
    Nat.choose_le_choose d hmq_le
  have hFsub_up_nat :
      Nat.factorial d * Nat.choose ((m - 1) * q) d ≤ ((m - 1) * q) ^ d :=
    factorial_mul_choose_le_pow ((m - 1) * q) d
  -- Cast the exact finite polynomial bound and component bounds to `ℝ`
  let df : ℝ := (Nat.factorial d : ℝ)
  let F : ℝ := df * (Nat.choose n d : ℝ)
  let Fmq : ℝ := df * (Nat.choose (m * q) d : ℝ)
  let Fsub : ℝ := df * (Nat.choose ((m - 1) * q) d : ℝ)
  let D : ℝ := (dominationNumber (tokenGraph (starGraph n) k) : ℝ)
  have hdf_pos : 0 < df := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hF_nonneg : 0 ≤ F := by positivity
  have hmain_nat := mul_dominationNumber_tokenGraph_star_surjection_le hk hm2 n
  rw [← hq_def] at hmain_nat
  have hmain_R :
      ((m : ℝ) * (q : ℝ)) * (df * D) + (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * Fmq ≤
        ((m : ℝ) * (q : ℝ)) * F +
          df * (Nat.choose (m * q) k : ℝ) +
          ((k - 2 : ℕ) : ℝ) * Fmq +
          (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * Fsub := by
    have h1 : (((m * q) * dominationNumber (tokenGraph (starGraph n) k) +
        ((m - 1) * q) * Nat.choose (m * q) d : ℕ) : ℝ) ≤
      (((m * q) * Nat.choose n d + Nat.choose (m * q) k +
        (k - 2) * Nat.choose (m * q) d +
        m * ((m - 1) * q) * Nat.choose ((m - 1) * q) d : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmain_nat
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hdf_pos)
    dsimp [F, Fmq, Fsub, D, df]
    push_cast at hmul
    linarith
  -- Piece A: `((m - 1) * q) * (F - Fmq) ≤ ((m - 1) * d * (m + d) * 2^(2d - 1)) * F`
  have hPieceA : (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * (F - Fmq) ≤
      (((m - 1) * d * (m + d) * 2 ^ (2 * d - 1) : ℕ) : ℝ) * F := by
    have hup_R : F ≤ ((m : ℝ) * ((q : ℝ) + 1)) ^ d := by
      have h := Nat.cast_le (α := ℝ).mpr hF_up_nat
      dsimp [F, df]; push_cast at h; linarith
    have hlo_R : ((m : ℝ) * (q : ℝ) - (d : ℝ)) ^ d ≤ Fmq := by
      have h := Nat.cast_le (α := ℝ).mpr hFmq_lo_nat
      push_cast at h
      have hsub_cast : (((m * q - d : ℕ) : ℝ)) = (m : ℝ) * (q : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub (by omega : d ≤ m * q), Nat.cast_mul]
      rw [hsub_cast] at h
      dsimp [Fmq, df]; linarith
    have hb_nonneg : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) - (d : ℝ) := by
      have : (d : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
        exact_mod_cast (by omega : d ≤ m * q)
      linarith
    have hba : (m : ℝ) * (q : ℝ) - (d : ℝ) ≤ (m : ℝ) * ((q : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) + (d : ℝ) := by positivity
      linarith
    have hmv := sub_pow_le_mul_sub_mul_pow hb_nonneg hba d
    have hdiff_sub : (m : ℝ) * ((q : ℝ) + 1) - ((m : ℝ) * (q : ℝ) - (d : ℝ)) =
        (m : ℝ) + (d : ℝ) := by ring
    rw [hdiff_sub] at hmv
    have hFF : F - Fmq ≤ (d : ℝ) * ((m : ℝ) + (d : ℝ)) * ((m : ℝ) * ((q : ℝ) + 1)) ^ (d - 1) := by
      linarith
    have hq_pow_R : (q : ℝ) * ((m : ℝ) * ((q : ℝ) + 1)) ^ (d - 1) ≤
        ((2 ^ (2 * d - 1) : ℕ) : ℝ) * F := by
      have h := Nat.cast_le (α := ℝ).mpr hpow_mq1_F
      dsimp [F, df]; push_cast at h ⊢; linarith
    have hm1_nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h1 : (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * (F - Fmq) ≤
        (((m - 1 : ℕ) : ℝ) * (d : ℝ) * ((m : ℝ) + (d : ℝ))) *
          ((q : ℝ) * ((m : ℝ) * ((q : ℝ) + 1)) ^ (d - 1)) := by
      have := mul_le_mul_of_nonneg_left hFF (mul_nonneg hm1_nonneg hq_nonneg)
      linarith
    have h2 : (((m - 1 : ℕ) : ℝ) * (d : ℝ) * ((m : ℝ) + (d : ℝ))) *
          ((q : ℝ) * ((m : ℝ) * ((q : ℝ) + 1)) ^ (d - 1)) ≤
        (((m - 1 : ℕ) : ℝ) * (d : ℝ) * ((m : ℝ) + (d : ℝ))) *
          (((2 ^ (2 * d - 1) : ℕ) : ℝ) * F) := by
      refine mul_le_mul_of_nonneg_left hq_pow_R ?_
      positivity
    push_cast at h2 ⊢
    linarith
  -- Piece B: `df * C(m * q, k) ≤ (1 / k) * ((m * q) * F)`
  have hPieceB : df * (Nat.choose (m * q) k : ℝ) ≤
      (1 / (k : ℝ)) * (((m : ℝ) * (q : ℝ)) * F) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 : (k : ℝ) * (Nat.choose (m * q) k : ℝ) ≤
        ((m : ℝ) * (q : ℝ)) * (Nat.choose n d : ℝ) := by
      exact_mod_cast hk_choose
    have h2 : (k : ℝ) * (df * (Nat.choose (m * q) k : ℝ)) ≤
        ((m : ℝ) * (q : ℝ)) * F := by
      have hm_df := mul_le_mul_of_nonneg_left h1 (le_of_lt hdf_pos)
      dsimp [F]; linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hk_pos]
    exact h2
  -- Piece C: `(k - 2) * Fmq ≤ (k - 2) * F`
  have hPieceC : ((k - 2 : ℕ) : ℝ) * Fmq ≤ ((k - 2 : ℕ) : ℝ) * F := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hFmq_le_F_nat) (le_of_lt hdf_pos)
  -- Piece D: `m * ((m - 1) * q) * Fsub ≤ ((m * q) * (m - 1) * r^d) * F + ((m - 1) * d^2 * 2^d) * F`
  let r : ℝ := 1 - 1 / (m : ℝ)
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hr_eq : r = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    dsimp [r]; rw [hm1_cast]; field_simp
  have hr_nonneg : 0 ≤ r := by rw [hr_eq]; positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hPieceD :
      (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * Fsub ≤
        ((m : ℝ) * (q : ℝ)) * (((m - 1 : ℕ) : ℝ) * r ^ d) * F +
          (((m - 1) * d ^ 2 * 2 ^ d : ℕ) : ℝ) * F := by
    have hsub_R : Fsub ≤ (((m - 1 : ℕ) : ℝ) * (q : ℝ)) ^ d := by
      have h := Nat.cast_le (α := ℝ).mpr hFsub_up_nat
      dsimp [Fsub, df]; push_cast at h; linarith
    have hprod_r : ((m - 1 : ℕ) : ℝ) * (q : ℝ) = r * ((m : ℝ) * (q : ℝ)) := by
      rw [hr_eq]; field_simp
    have hsub_r : Fsub ≤ r ^ d * ((m : ℝ) * (q : ℝ)) ^ d := by
      rw [hprod_r, mul_pow] at hsub_R
      exact hsub_R
    have hlo_F : ((m : ℝ) * (q : ℝ) - (d : ℝ)) ^ d ≤ F := by
      have h1 : (m * q - d) ^ d ≤ Nat.factorial d * Nat.choose n d :=
        le_trans hFmq_lo_nat (Nat.mul_le_mul_left _ hFmq_le_F_nat)
      have h := Nat.cast_le (α := ℝ).mpr h1
      push_cast at h
      have hsub_cast : (((m * q - d : ℕ) : ℝ)) = (m : ℝ) * (q : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub (by omega : d ≤ m * q), Nat.cast_mul]
      rw [hsub_cast] at h
      dsimp [F, df]; linarith
    have hb_nonneg : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) - (d : ℝ) := by
      have : (d : ℝ) ≤ (m : ℝ) * (q : ℝ) := by exact_mod_cast (by omega : d ≤ m * q)
      linarith
    have hba2 : (m : ℝ) * (q : ℝ) - (d : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
      have : (0 : ℝ) ≤ (d : ℝ) := by positivity
      linarith
    have hmv := sub_pow_le_mul_sub_mul_pow hb_nonneg hba2 d
    have hdiff_d : (m : ℝ) * (q : ℝ) - ((m : ℝ) * (q : ℝ) - (d : ℝ)) = (d : ℝ) := by ring
    rw [hdiff_d] at hmv
    have hmq_d_bound : ((m : ℝ) * (q : ℝ)) ^ d ≤
        F + (d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1) := by
      have : (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 := by ring
      linarith
    have hrd_le_one : r ^ d ≤ 1 := pow_le_one₀ hr_nonneg hr_le_one
    have hFsub_bound : Fsub ≤ r ^ d * F + (d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hmq_d_bound (pow_nonneg hr_nonneg d)
      have h2 : r ^ d * ((d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1)) ≤
          1 * ((d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_right hrd_le_one (by positivity)
      linarith
    have hmul_Fsub := mul_le_mul_of_nonneg_left hFsub_bound
      (by positivity : 0 ≤ (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (q : ℝ)))
    have hmq_pow_eq : ((m : ℝ) * (q : ℝ)) * ((m : ℝ) * (q : ℝ)) ^ (d - 1) =
        ((m : ℝ) * (q : ℝ)) ^ d := by
      have hhd : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hhd, pow_succ']
    have hpow_mq_R : ((m : ℝ) * (q : ℝ)) ^ d ≤ ((2 ^ d : ℕ) : ℝ) * F := by
      have h := Nat.cast_le (α := ℝ).mpr hpow_mq_F
      dsimp [F, df]; push_cast at h ⊢; linarith
    have htail :
        (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (q : ℝ)) *
            ((d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1)) ≤
          (((m - 1) * d ^ 2 * 2 ^ d : ℕ) : ℝ) * F := by
      have hrew : (m : ℝ) * (((m - 1 : ℕ) : ℝ) * (q : ℝ)) *
            ((d : ℝ) ^ 2 * ((m : ℝ) * (q : ℝ)) ^ (d - 1)) =
          (((m - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2) *
            (((m : ℝ) * (q : ℝ)) * ((m : ℝ) * (q : ℝ)) ^ (d - 1)) := by ring
      rw [hrew, hmq_pow_eq]
      have h3 := mul_le_mul_of_nonneg_left hpow_mq_R
        (by positivity : 0 ≤ ((m - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2)
      push_cast at h3 ⊢
      linarith
    linarith
  -- Bound `(C_err : ℝ) * F ≤ ε * ((m * q) * F)`
  have hC_lt : (C_err : ℝ) < ε * ((m : ℝ) * (q : ℝ)) := by
    have h1 : (C_err : ℝ) / ε < (q : ℝ) := by
      calc (C_err : ℝ) / ε < (M : ℝ) := hM
        _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hq_M
    have h2 : (C_err : ℝ) < (q : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hqe_nonneg : (0 : ℝ) ≤ (q : ℝ) * ε := by positivity
    have h3 : (1 : ℝ) * ((q : ℝ) * ε) ≤ (m : ℝ) * ((q : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right hm1_R hqe_nonneg
    linarith
  have hCerr_F : (C_err : ℝ) * F ≤ ε * (((m : ℝ) * (q : ℝ)) * F) := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hC_lt) hF_nonneg
    linarith
  have hCerr_expand : (C_err : ℝ) =
      (((m - 1) * d * (m + d) * 2 ^ (2 * d - 1) : ℕ) : ℝ) +
        ((k - 2 : ℕ) : ℝ) +
        (((m - 1) * d ^ 2 * 2 ^ d : ℕ) : ℝ) := by
    dsimp [C_err]
    push_cast
    ring
  have h1m_ident : ((m : ℝ) * (q : ℝ)) * F - (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * F =
      (1 / (m : ℝ)) * (((m : ℝ) * (q : ℝ)) * F) := by
    rw [hm1_cast]
    field_simp
    ring
  -- Combine all pieces to obtain `(m * q) * (df * D) ≤ (m * q) * df * (...) * C(n, d)`
  have hcombined : ((m : ℝ) * (q : ℝ)) * (df * D) ≤
      (((m : ℝ) * (q : ℝ)) * df) *
        ((1 / (m : ℝ) + 1 / (k : ℝ) + ((m - 1 : ℕ) : ℝ) * r ^ d + ε) *
          (Nat.choose n d : ℝ)) := by
    have hF_def : F = df * (Nat.choose n d : ℝ) := rfl
    have hlhs : ((m : ℝ) * (q : ℝ)) * (df * D) ≤
        (((m : ℝ) * (q : ℝ)) * F - (((m - 1 : ℕ) : ℝ) * (q : ℝ)) * F) +
          (1 / (k : ℝ)) * (((m : ℝ) * (q : ℝ)) * F) +
          ((m : ℝ) * (q : ℝ)) * (((m - 1 : ℕ) : ℝ) * r ^ d) * F +
          ε * (((m : ℝ) * (q : ℝ)) * F) := by
      rw [hCerr_expand] at hCerr_F
      linarith
    rw [h1m_ident] at hlhs
    dsimp [F] at hlhs
    linarith
  have hmq_df_pos : 0 < ((m : ℝ) * (q : ℝ)) * df := by
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    positivity
  have hrew_lhs : ((m : ℝ) * (q : ℝ)) * (df * D) = (((m : ℝ) * (q : ℝ)) * df) * D := by ring
  rw [hrew_lhs] at hcombined
  exact le_of_mul_le_mul_left hcombined hmq_df_pos

/-- Concrete asymptotic domination bound for `k = 8` (`m = 3`):
`γ(F_8(S_n)) ≤ (10067 / 17496 + ε) C(n, 7)` (`≈ 0.5754 < 0.6601` best prior). -/
theorem eventually_dominationNumber_tokenGraph_star_8_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 8) : ℝ) ≤
        (10067 / 17496 + ε) * (Nat.choose n 7 : ℝ) := by
  rcases eventually_dominationNumber_tokenGraph_star_le_surjection
    (k := 8) (m := 3) (by omega) (by omega) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  norm_num at h ⊢
  linarith

/-- Concrete asymptotic domination bound for `k = 9` (`m = 3`):
`γ(F_9(S_n)) ≤ (3428 / 6561 + ε) C(n, 8)` (`≈ 0.5225 < 7 / 12 ≈ 0.5833` best prior). -/
theorem eventually_dominationNumber_tokenGraph_star_9_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 9) : ℝ) ≤
        (3428 / 6561 + ε) * (Nat.choose n 8 : ℝ) := by
  rcases eventually_dominationNumber_tokenGraph_star_le_surjection
    (k := 9) (m := 3) (by omega) (by omega) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  norm_num at h ⊢
  linarith

/-- Concrete asymptotic domination bound for `k = 10` (`m = 3`):
`γ(F_10(S_n)) ≤ (95533 / 196830 + ε) C(n, 9)` (`≈ 0.4854 < 1 / 2 < 0.6536` best prior). -/
theorem eventually_dominationNumber_tokenGraph_star_10_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 10) : ℝ) ≤
        (95533 / 196830 + ε) * (Nat.choose n 9 : ℝ) := by
  rcases eventually_dominationNumber_tokenGraph_star_le_surjection
    (k := 10) (m := 3) (by omega) (by omega) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  norm_num at h ⊢
  linarith

/-- For every `k ≥ 10`, `2 * γ(F_k(S_n)) < C(n, k - 1)` for all sufficiently large `n`,
uniformly breaking the `1 / 2` density barrier of all prior constructions. -/
theorem eventually_two_mul_dominationNumber_tokenGraph_star_lt_of_ge_10
    {k : ℕ} (hk10 : 10 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 * dominationNumber (tokenGraph (starGraph n) k) < Nat.choose n (k - 1) := by
  rcases eventually_dominationNumber_tokenGraph_star_le_surjection
    (k := k) (m := 3) (by omega) (by omega) (1 / 100) (by norm_num) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ k, fun n hn => ?_⟩
  have h1 := hN₀ n (le_trans (le_max_left _ _) hn)
  have h1k : 1 / (k : ℝ) ≤ 1 / 10 := by
    have hk_R : (10 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk10
    exact one_div_le_one_div_of_le (by norm_num) hk_R
  have hpow9 : (1 - 1 / (3 : ℝ)) ^ (k - 1) ≤ (1 - 1 / (3 : ℝ)) ^ 9 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hconst : (1 / (3 : ℝ) + 1 / (k : ℝ) + ((3 - 1 : ℕ) : ℝ) * (1 - 1 / (3 : ℝ)) ^ (k - 1) +
      1 / 100) < 1 / 2 := by
    norm_num at h1k hpow9 ⊢
    linarith
  have hpos_choose : (0 : ℝ) < (Nat.choose n (k - 1) : ℝ) := by
    have hnk : k - 1 ≤ n := by have := le_trans (le_max_right N₀ k) hn; omega
    exact Nat.cast_pos.mpr (Nat.choose_pos hnk)
  have hlt_R : (2 : ℝ) * (dominationNumber (tokenGraph (starGraph n) k) : ℝ) <
      (Nat.choose n (k - 1) : ℝ) := by
    have h2 := mul_lt_mul_of_pos_right hconst hpos_choose
    linarith
  exact_mod_cast hlt_R

/-- Elementary Bernoulli lower bound `1 + d * x ≤ (1 + x)^d` for `0 ≤ x` in `ℝ`. -/
private lemma one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ d : ℕ, 1 + (d : ℝ) * x ≤ (1 + x) ^ d
  | 0 => by simp
  | d + 1 => by
    have hih := one_add_mul_le_pow hx d
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hih h1x
    have hdx2 : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    nlinarith

/-- Vanishing asymptotic domination density for `k`-token graphs of stars as `k → ∞`:
for every `η > 0`, there exists `K₀` such that for every `k ≥ K₀`,
`γ(F_k(S_n)) ≤ η * C(n, k - 1)` holds for all sufficiently large `n`. -/
theorem vanishing_asymptotic_domination_density_tokenGraph_star
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (dominationNumber (tokenGraph (starGraph n) k) : ℝ) ≤
          η * (Nat.choose n (k - 1) : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / η)
  let m : ℕ := max 2 (M + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_gt : 4 / η < (m : ℝ) := by
    calc 4 / η < (M : ℝ) := hM
      _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have h1m_lt : 1 / (m : ℝ) < η / 4 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
    have h := (div_lt_iff₀ hη).mp hm_gt
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 * ((m - 1 : ℕ) : ℝ) ^ 2 / η)
  refine ⟨max (max 3 m) (K₁ + 2), fun k hk => ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_trans (le_max_left 3 m) (le_max_left _ _)) hk
  have hmk : m ≤ k := le_trans (le_trans (le_max_right 3 m) (le_max_left _ _)) hk
  have hkK₁ : K₁ + 2 ≤ k := le_trans (le_max_right _ _) hk
  have h1k_lt : 1 / (k : ℝ) < η / 4 := by
    have hle : 1 / (k : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hmk)
    exact lt_of_le_of_lt hle h1m_lt
  -- Bound `(m - 1) * (1 - 1 / m)^(k - 1) ≤ (m - 1)^2 / (k - 1) < η / 4` via Bernoulli
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  have hbern : (((k - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤
      (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (k - 1) := by
    have hb := one_add_mul_le_pow (x := 1 / ((m - 1 : ℕ) : ℝ)) (by positivity) (k - 1)
    have : ((k - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) =
        ((k - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by ring
    linarith
  have hprod_one : (1 - 1 / (m : ℝ)) * (1 + 1 / ((m - 1 : ℕ) : ℝ)) = 1 := by
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
      linarith
    rw [hm1_cast]
    field_simp
    ring
  have hpow_prod_one :
      (1 - 1 / (m : ℝ)) ^ (k - 1) * (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (k - 1) = 1 := by
    rw [← mul_pow, hprod_one, one_pow]
  have hr_nonneg : 0 ≤ (1 - 1 / (m : ℝ)) ^ (k - 1) := by
    apply pow_nonneg
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hterm3_le : ((m - 1 : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) ^ (k - 1) ≤
      ((m - 1 : ℕ) : ℝ) ^ 2 / ((k - 1 : ℕ) : ℝ) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hk1_pos]
    have hmul := mul_le_mul_of_nonneg_left hbern hr_nonneg
    rw [hpow_prod_one] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg ((m - 1 : ℕ) : ℝ))
    have hcancel : ((m - 1 : ℕ) : ℝ) ^ 2 *
        ((1 - 1 / (m : ℝ)) ^ (k - 1) * (((k - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))) =
        ((m - 1 : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) := by
      have hne : ((m - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
      field_simp
    linarith
  have hterm3_lt : ((m - 1 : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) ^ (k - 1) < η / 4 := by
    have hk1_gt : 4 * ((m - 1 : ℕ) : ℝ) ^ 2 / η < ((k - 1 : ℕ) : ℝ) := by
      calc 4 * ((m - 1 : ℕ) : ℝ) ^ 2 / η < (K₁ : ℝ) := hK₁
        _ < ((K₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have h1 := (div_lt_iff₀ hη).mp hk1_gt
    have h2 : ((m - 1 : ℕ) : ℝ) ^ 2 / ((k - 1 : ℕ) : ℝ) < η / 4 := by
      rw [div_lt_div_iff₀ hk1_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact lt_of_le_of_lt hterm3_le h2
  rcases eventually_dominationNumber_tokenGraph_star_le_surjection
    hk3 hm2 (η / 4) (by linarith) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  have hchoose_nonneg : (0 : ℝ) ≤ (Nat.choose n (k - 1) : ℝ) := by positivity
  have hcoef_le : 1 / (m : ℝ) + 1 / (k : ℝ) +
      ((m - 1 : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) ^ (k - 1) + η / 4 ≤ η := by linarith
  exact le_trans h (mul_le_mul_of_nonneg_right hcoef_le hchoose_nonneg)

/-- Standalone pure-Mathlib `Finset` formulation of the vanishing asymptotic domination
density theorem for `k`-token graphs of stars, using zero custom project definitions
in the theorem statement. -/
theorem exists_star_token_dominating_finset_vanishing_density
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ 𝒟 : Finset (Finset (Option (Fin n))),
          (∀ S ∈ 𝒟, S.card = k) ∧
          (∀ T : Finset (Option (Fin n)), T.card = k →
            T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧
              (none : Option (Fin n)) ∈ symmDiff T S) ∧
          (𝒟.card : ℝ) ≤ η * (Nat.choose n (k - 1) : ℝ) := by
  rcases vanishing_asymptotic_domination_density_tokenGraph_star η hη with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun k hk => ?_⟩
  rcases hK₀ k hk with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  rcases exists_star_token_dominating_finset_le
    (le_refl (dominationNumber (tokenGraph (starGraph n) k))) with
    ⟨𝒟, hunif, hdom, hcard⟩
  refine ⟨𝒟, hunif, hdom, ?_⟩
  exact le_trans (Nat.cast_le.mpr hcard) (hN₀ n hn)

end AsymptoticAndVanishingBounds

end TruthMines.StarTokenGraphDomination
