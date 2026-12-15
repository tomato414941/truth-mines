/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.EnvyCycle

/-!
# Dominated-Pool Extension, Complete `EFX₀` for `|G| ≤ |ι| + 1`, and Excess-Two Source Dichotomy

When agents have heterogeneous ordinal rankings over goods, greedy insertion of an unassigned good
`r` into an unenvied agent `s`'s bundle need not satisfy `v_i(r) ≤ v_i(h)` for `h ∈ X s`. However,
whenever `r` is **globally bundle-dominated** (`∀ i, v_i(r) ≤ v_i(X_i)`)—an invariant guaranteed
for *all* leftover goods after one round of sequential greedy picking (Round-Robin Round 1) and
preserved under Pareto-dominating envy-cycle rotations—we prove:

1. **Unenvied Sub-Singleton Dominated Insertion (`isEFX0_insert_unenvied_of_card_le_one`)**:
   In *any* partial `EFX₀` allocation `X` of `S`, if an unassigned item `r ∉ S` satisfies
   `∀ i, v_i(r) ≤ v_i(X_i)` and `s` is an unenvied agent with `(X s).card ≤ 1`, inserting `r` into
   `X s` preserves `IsBundleAllocation` and strong `IsEFX0` (with zero assumptions on ties or
   zero-valued goods).
2. **Round-1 Sequential Greedy Picking (`exists_roundOne_singleton_dominated`)**:
   Whenever `|ι| ≤ |G|`, one round of sequential greedy picking constructs a partial `EFX₀`
   singleton allocation `X` of an `|ι|`-element subset `S ⊆ G` (`∀ j, (X j).card = 1`) such that
   every agent weakly prefers her singleton to *every* leftover good `r ∈ Finset.univ \ S`
   (`∀ i, ∀ r ∉ S, v_i(r) ≤ v_i(X_i)`).
3. **Unconditional Complete `EFX₀` for `|G| ≤ |ι| + 1` (`exists_complete_efx0_of_card_le_add_one`)**:
   Every nonnegative additive fair-division instance with `[Nonempty ι]` and `|G| ≤ |ι| + 1` admits
   a complete strong `EFX₀` allocation.
4. **Excess-Two Unique-Pair-Source Dichotomy (`excess_two_efx0_or_unique_pair_source`)**:
   When `|G| = |ι| + 2`, Round-1 picking + dominated insertion + Pareto envy-cycle rotation either
   immediately yields a complete strong `EFX₀` allocation or reduces the leftover single item
   `r₂` to a sharp `(n + 1)`-item `EFX₀` configuration in which a single pair-holder `p`
   (`(X' p).card = 2`) is the *unique* unenvied agent in the economy while every other agent
   `j ≠ p` holds a singleton `(X' j).card = 1` and is strictly envied.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section SmallExcess

variable {ι G R : Type*}

/-- Inserting a globally bundle-dominated item `r ∉ S` (`∀ i, v_i(r) ≤ v_i(X_i)`) into an unenvied
agent `s` whose current bundle has cardinality `≤ 1` preserves `IsBundleAllocation` and `IsEFX0`. -/
theorem isEFX0_insert_unenvied_of_card_le_one [Fintype ι] [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v)
    {S : Finset G} {X : ι → Finset G} (halloc : IsBundleAllocation S X) (hefx : IsEFX0 v X)
    {s : ι} (hunenv : ∀ i : ι, bundleVal (v i) (X s) ≤ bundleVal (v i) (X i))
    (hcard_s : (X s).card ≤ 1)
    {r : G} (hr : r ∉ S) (hdom : ∀ i : ι, v i r ≤ bundleVal (v i) (X i)) :
    IsBundleAllocation (insert r S) (Function.update X s (insert r (X s))) ∧
      IsEFX0 v (Function.update X s (insert r (X s))) := by
  let X' : ι → Finset G := Function.update X s (insert r (X s))
  have hnot_mem : ∀ j : ι, r ∉ X j := by
    intro j hj
    apply hr
    rw [← halloc.2]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  have halloc' : IsBundleAllocation (insert r S) X' := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases his : i = s
      · subst his
        have hjs : j ≠ i := hij.symm
        dsimp only [X']
        simp only [Function.update_self, Function.update_of_ne hjs]
        exact Finset.disjoint_insert_left.mpr ⟨hnot_mem j, halloc.1 i j hij⟩
      · by_cases hjs : j = s
        · subst hjs
          dsimp only [X']
          simp only [Function.update_self, Function.update_of_ne his]
          exact Finset.disjoint_insert_right.mpr ⟨hnot_mem i, halloc.1 i j hij⟩
        · dsimp only [X']
          simp only [Function.update_of_ne his, Function.update_of_ne hjs]
          exact halloc.1 i j hij
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, hgi⟩
        by_cases his : i = s
        · subst his
          dsimp only [X'] at hgi
          simp only [Function.update_self, Finset.mem_insert] at hgi
          rcases hgi with rfl | hgs
          · exact Or.inl rfl
          · refine Or.inr ?_
            rw [← halloc.2]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hgs⟩
        · dsimp only [X'] at hgi
          simp only [Function.update_of_ne his] at hgi
          refine Or.inr ?_
          rw [← halloc.2]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hgi⟩
      · rintro (rfl | hgS)
        · exact ⟨s, by simp [X']⟩
        · rw [← halloc.2] at hgS
          rcases Finset.mem_biUnion.mp hgS with ⟨i, _, hgi⟩
          by_cases his : i = s
          · subst his
            exact ⟨i, by simp [X', hgi]⟩
          · exact ⟨i, by simp [X', his, hgi]⟩
  refine ⟨halloc', ?_⟩
  have hown_ge : ∀ i : ι, bundleVal (v i) (X i) ≤ bundleVal (v i) (X' i) := by
    intro i
    by_cases his : i = s
    · subst his
      dsimp only [X']
      simp only [Function.update_self]
      rw [bundleVal_insert (v i) (hnot_mem i)]
      exact le_add_of_nonneg_left (hv i r)
    · simp [X', his]
  intro i j g hgj
  by_cases hjs : j = s
  · subst hjs
    simp only [Function.update_self] at hgj ⊢
    rcases Finset.mem_insert.mp hgj with rfl | hgs
    · rw [Finset.erase_insert (hnot_mem j)]
      exact le_trans (hunenv i) (hown_ge i)
    · have hsing : X j = {g} := by
        have hpos : 1 ≤ (X j).card := Finset.card_pos.mpr ⟨g, hgs⟩
        have hc1 : (X j).card = 1 := by omega
        rcases Finset.card_eq_one.mp hc1 with ⟨z, hz⟩
        rw [hz] at hgs ⊢
        rw [Finset.mem_singleton.mp hgs]
      have hgne : g ≠ r := fun hEq => hnot_mem j (hEq ▸ hgs)
      have her_eq : (insert r (X j)).erase g = {r} := by
        rw [hsing]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzg, rfl | rfl⟩
          · rfl
          · exact False.elim (hzg rfl)
        · rintro rfl
          exact ⟨hgne.symm, Or.inl rfl⟩
      rw [her_eq, bundleVal_singleton]
      exact le_trans (hdom i) (hown_ge i)
  · simp only [Function.update_of_ne hjs] at hgj ⊢
    exact le_trans (hefx i j g hgj) (hown_ge i)

/-- **Round-1 Sequential Greedy Picking Lemma**:
Whenever `|ι| ≤ |G|`, one round of sequential greedy picking assigns each agent `i : ι` a distinct
singleton `X i = {p_i}` covering an `|ι|`-element subset `S ⊆ G` such that every agent weakly
prefers her singleton to every unassigned good `r ∉ S`. -/
theorem exists_roundOne_singleton_dominated [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v)
    (hle : Fintype.card ι ≤ Fintype.card G) :
    ∃ (S : Finset G) (X : ι → Finset G),
      S.card = Fintype.card ι ∧
        IsBundleAllocation S X ∧
          (∀ j : ι, (X j).card = 1) ∧
            IsEFX0 v X ∧
              (∀ i : ι, ∀ r : G, r ∉ S → v i r ≤ bundleVal (v i) (X i)) := by
  let n : ℕ := Fintype.card ι
  let a : Fin n ≃ ι := (Fintype.equivFin ι).symm
  suffices hstep : ∀ k : ℕ, k ≤ n →
      ∃ (S : Finset G) (p : Fin n → G),
        S.card = k ∧
          (∀ t : Fin n, t.val < k → p t ∈ S) ∧
          (∀ t₁ t₂ : Fin n, t₁.val < k → t₂.val < k → p t₁ = p t₂ → t₁ = t₂) ∧
          (∀ t : Fin n, t.val < k → ∀ r : G, r ∉ S → v (a t) r ≤ v (a t) (p t)) by
    rcases hstep n (le_refl n) with ⟨S, p, hScard, hp_mem, hp_inj, hp_dom⟩
    let X : ι → Finset G := fun i => {p (a.symm i)}
    have hX_card : ∀ j : ι, (X j).card = 1 := fun _ => Finset.card_singleton _
    have hp_full_inj : Function.Injective p := by
      intro t₁ t₂ hEq
      exact hp_inj t₁ t₂ t₁.isLt t₂.isLt hEq
    have hX_alloc : IsBundleAllocation S X := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        simp only [X, Finset.disjoint_singleton]
        intro hEq
        exact hij (a.symm.injective (hp_full_inj hEq))
      · apply Finset.eq_of_subset_of_card_le
        · intro g hg
          rcases Finset.mem_biUnion.mp hg with ⟨i, _, hgi⟩
          rw [Finset.mem_singleton.mp hgi]
          exact hp_mem (a.symm i) (a.symm i).isLt
        · have himg : Finset.univ.biUnion X = Finset.univ.image (p ∘ a.symm) := by
            ext g
            simp [X, eq_comm]
          rw [himg, Finset.card_image_of_injective _ (hp_full_inj.comp a.symm.injective),
            Finset.card_univ, hScard]
    refine ⟨S, X, hScard, hX_alloc, hX_card,
      isEFX0_of_card_le_one hv (fun j => le_of_eq (hX_card j)), ?_⟩
    intro i r hr
    dsimp only [X]
    rw [bundleVal_singleton]
    have h := hp_dom (a.symm i) (a.symm i).isLt r hr
    simpa using h
  intro k
  induction k with
  | zero =>
    intro _
    by_cases hG : Nonempty G
    · refine ⟨∅, fun _ => @Classical.arbitrary G hG, rfl, ?_, ?_, ?_⟩
      · intro _ ht; exact False.elim (Nat.not_lt_zero _ ht)
      · intro _ _ ht _; exact False.elim (Nat.not_lt_zero _ ht)
      · intro _ ht; exact False.elim (Nat.not_lt_zero _ ht)
    · have hcG : Fintype.card G = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hG)
      have hn0 : n = 0 := by omega
      refine ⟨∅, fun t => False.elim (by have := t.isLt; omega), rfl, ?_, ?_, ?_⟩
      · intro _ ht; exact False.elim (Nat.not_lt_zero _ ht)
      · intro _ _ ht _; exact False.elim (Nat.not_lt_zero _ ht)
      · intro _ ht; exact False.elim (Nat.not_lt_zero _ ht)
  | succ k ih =>
    intro hk1
    have hk : k < n := by omega
    rcases ih (le_of_lt hk) with ⟨S, p, hScard, hp_mem, hp_inj, hp_dom⟩
    let rem : Finset G := Finset.univ \ S
    have hrem_ne : rem.Nonempty := by
      apply Finset.card_pos.mp
      have hcd : (Finset.univ \ S).card = Fintype.card G - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [hScard] at hcd
      dsimp only [rem]
      omega
    let tk : Fin n := ⟨k, hk⟩
    rcases Finset.exists_max_image rem (fun g => v (a tk) g) hrem_ne with ⟨g_k, hgk_rem, hgk_max⟩
    have hgk_notS : g_k ∉ S := (Finset.mem_sdiff.mp hgk_rem).2
    let S' : Finset G := insert g_k S
    let p' : Fin n → G := Function.update p tk g_k
    refine ⟨S', p', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hgk_notS, hScard]
    · intro t ht
      by_cases hte : t = tk
      · subst hte
        simp [S', p']
      · have hlt : t.val < k := by
          have : t.val ≠ k := fun h => hte (Fin.ext h)
          omega
        dsimp only [p', S']
        rw [Function.update_of_ne hte]
        exact Finset.mem_insert_of_mem (hp_mem t hlt)
    · intro t₁ t₂ ht₁ ht₂ hEq
      by_cases h₁ : t₁ = tk <;> by_cases h₂ : t₂ = tk
      · exact h₁.trans h₂.symm
      · subst h₁
        have hlt₂ : t₂.val < k := by
          have : t₂.val ≠ k := fun h => h₂ (Fin.ext h)
          omega
        dsimp only [p'] at hEq
        rw [Function.update_self, Function.update_of_ne h₂] at hEq
        exact False.elim (hgk_notS (hEq ▸ hp_mem t₂ hlt₂))
      · subst h₂
        have hlt₁ : t₁.val < k := by
          have : t₁.val ≠ k := fun h => h₁ (Fin.ext h)
          omega
        dsimp only [p'] at hEq
        rw [Function.update_self, Function.update_of_ne h₁] at hEq
        exact False.elim (hgk_notS (hEq.symm ▸ hp_mem t₁ hlt₁))
      · have hlt₁ : t₁.val < k := by
          have : t₁.val ≠ k := fun h => h₁ (Fin.ext h)
          omega
        have hlt₂ : t₂.val < k := by
          have : t₂.val ≠ k := fun h => h₂ (Fin.ext h)
          omega
        dsimp only [p'] at hEq
        rw [Function.update_of_ne h₁, Function.update_of_ne h₂] at hEq
        exact hp_inj t₁ t₂ hlt₁ hlt₂ hEq
    · intro t ht r hr_notS'
      have hr_notS : r ∉ S := fun hm => hr_notS' (Finset.mem_insert_of_mem hm)
      by_cases hte : t = tk
      · subst hte
        dsimp only [p']
        rw [Function.update_self]
        have hr_rem : r ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_notS⟩
        exact hgk_max r hr_rem
      · have hlt : t.val < k := by
          have : t.val ≠ k := fun h => hte (Fin.ext h)
          omega
        dsimp only [p']
        rw [Function.update_of_ne hte]
        exact hp_dom t hlt r hr_notS

/-- **Unconditional Complete Strong `EFX₀` Existence for `|G| ≤ |ι| + 1`**:
Every nonnegative additive fair-division instance with `[Nonempty ι]` and `|G| ≤ |ι| + 1` admits a
complete strong `EFX₀` allocation. -/
theorem exists_complete_efx0_of_card_le_add_one [Fintype ι] [Nonempty ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v)
    (hle : Fintype.card G ≤ Fintype.card ι + 1) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  by_cases hle0 : Fintype.card G ≤ Fintype.card ι
  · exact exists_complete_efx0_of_card_le hv hle0
  · have heq : Fintype.card G = Fintype.card ι + 1 := by omega
    rcases exists_roundOne_singleton_dominated hv (by omega) with
      ⟨S, X₀, hScard, halloc₀, hcard₀, hefx₀, hdom₀⟩
    have hrem_card : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard, heq]
      omega
    rcases Finset.card_eq_one.mp hrem_card with ⟨r, hr_eq⟩
    have hr_mem : r ∈ Finset.univ \ S := by
      rw [hr_eq]
      exact Finset.mem_singleton_self r
    have hr_notS : r ∉ S := (Finset.mem_sdiff.mp hr_mem).2
    rcases exists_pareto_perm_unenvied v X₀ with ⟨σ, s, hσ_le, hunenv⟩
    let X₁ : ι → Finset G := fun i => X₀ (σ i)
    have halloc₁ : IsBundleAllocation S X₁ := halloc₀.comp_perm σ
    have hefx₁ : IsEFX0 v X₁ := hefx₀.comp_perm_of_le σ hσ_le
    have hcard₁ : (X₁ s).card ≤ 1 := le_of_eq (hcard₀ (σ s))
    have hdom₁ : ∀ i : ι, v i r ≤ bundleVal (v i) (X₁ i) :=
      fun i => le_trans (hdom₀ i r hr_notS) (hσ_le i)
    rcases isEFX0_insert_unenvied_of_card_le_one hv halloc₁ hefx₁ hunenv hcard₁ hr_notS hdom₁ with
      ⟨halloc_fin, hefx_fin⟩
    have hins_univ : insert r S = Finset.univ := by
      ext g
      simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hgS : g ∈ S
      · exact Or.inr hgS
      · left
        have hgsd : g ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgS⟩
        rw [hr_eq] at hgsd
        exact Finset.mem_singleton.mp hgsd
    rw [hins_univ] at halloc_fin
    exact ⟨Function.update X₁ s (insert r (X₁ s)), halloc_fin, hefx_fin⟩

/-- **Excess-Two (`|G| = |ι| + 2`) Unique-Pair-Source Dichotomy**:
When `|G| = |ι| + 2` (`[Nonempty ι]`), Round-1 sequential picking + first leftover insertion +
Pareto envy-cycle rotation either immediately produces a complete strong `EFX₀` allocation or
reduces the instance to a single leftover item `r₂` and an `(n + 1)`-item `EFX₀` partial allocation
`X'` of `Finset.univ \ {r₂}` in which every agent `i` dominates `r₂` (`v_i(r₂) ≤ v_i(X'_i)`), a
single pair-holder `p` (`(X' p).card = 2`) is the *unique* unenvied agent, and every other agent
`j ≠ p` holds a singleton `(X' j).card = 1` and is strictly envied by some agent. -/
theorem excess_two_efx0_or_unique_pair_source [Fintype ι] [Nonempty ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v)
    (hcardG : Fintype.card G = Fintype.card ι + 2) :
    (∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X) ∨
      ∃ (r₂ : G) (p : ι) (X' : ι → Finset G),
        IsBundleAllocation (Finset.univ.erase r₂) X' ∧
          IsEFX0 v X' ∧
            (∀ i : ι, v i r₂ ≤ bundleVal (v i) (X' i)) ∧
              (X' p).card = 2 ∧
                (∀ j : ι, j ≠ p → (X' j).card = 1) ∧
                  (∀ i : ι, bundleVal (v i) (X' p) ≤ bundleVal (v i) (X' i)) ∧
                    (∀ j : ι, j ≠ p → ∃ i : ι, bundleVal (v i) (X' i) < bundleVal (v i) (X' j)) := by
  rcases exists_roundOne_singleton_dominated hv (by omega) with
    ⟨S, X₀, hScard, halloc₀, hcard₀, hefx₀, hdom₀⟩
  have hrem_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard, hcardG]
    omega
  rcases Finset.card_eq_two.mp hrem_card with ⟨r₁, r₂, hr₁₂, hr_eq⟩
  have hr₁_notS : r₁ ∉ S := by
    have hm : r₁ ∈ Finset.univ \ S := by rw [hr_eq]; simp
    exact (Finset.mem_sdiff.mp hm).2
  have hr₂_notS : r₂ ∉ S := by
    have hm : r₂ ∈ Finset.univ \ S := by rw [hr_eq]; simp
    exact (Finset.mem_sdiff.mp hm).2
  rcases exists_pareto_perm_unenvied v X₀ with ⟨σ₁, s₁, hσ₁_le, hunenv₁⟩
  let X₁ : ι → Finset G := fun i => X₀ (σ₁ i)
  have halloc₁ : IsBundleAllocation S X₁ := halloc₀.comp_perm σ₁
  have hefx₁ : IsEFX0 v X₁ := hefx₀.comp_perm_of_le σ₁ hσ₁_le
  have hdom₁_r₁ : ∀ i : ι, v i r₁ ≤ bundleVal (v i) (X₁ i) :=
    fun i => le_trans (hdom₀ i r₁ hr₁_notS) (hσ₁_le i)
  have hdom₁_r₂ : ∀ i : ι, v i r₂ ≤ bundleVal (v i) (X₁ i) :=
    fun i => le_trans (hdom₀ i r₂ hr₂_notS) (hσ₁_le i)
  rcases isEFX0_insert_unenvied_of_card_le_one hv halloc₁ hefx₁ hunenv₁
      (le_of_eq (hcard₀ (σ₁ s₁))) hr₁_notS hdom₁_r₁ with ⟨halloc₂, hefx₂⟩
  let X₂ : ι → Finset G := Function.update X₁ s₁ (insert r₁ (X₁ s₁))
  have hr₁_not_X₁s : r₁ ∉ X₁ s₁ := by
    intro hm
    apply hr₁_notS
    rw [← halloc₁.2]
    exact Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _, hm⟩
  have hcard_X₂_s₁ : (X₂ s₁).card = 2 := by
    dsimp only [X₂]
    rw [Function.update_self, Finset.card_insert_of_notMem hr₁_not_X₁s, hcard₀ (σ₁ s₁)]
  have hcard_X₂_ne : ∀ j : ι, j ≠ s₁ → (X₂ j).card = 1 := by
    intro j hj
    dsimp only [X₂]
    rw [Function.update_of_ne hj]
    exact hcard₀ (σ₁ j)
  have hdom₂_r₂ : ∀ i : ι, v i r₂ ≤ bundleVal (v i) (X₂ i) := by
    intro i
    refine le_trans (hdom₁_r₂ i) ?_
    by_cases his : i = s₁
    · subst his
      dsimp only [X₂]
      rw [Function.update_self, bundleVal_insert (v i) hr₁_not_X₁s]
      exact le_add_of_nonneg_left (hv i r₁)
    · dsimp only [X₂]
      rw [Function.update_of_ne his]
  have hins_eq_erase : insert r₁ S = Finset.univ.erase r₂ := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | hgS)
      · exact hr₁₂
      · exact fun hEq => hr₂_notS (hEq ▸ hgS)
    · intro hne₂
      by_cases hgS : g ∈ S
      · exact Or.inr hgS
      · left
        have hm : g ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgS⟩
        rw [hr_eq] at hm
        rcases Finset.mem_insert.mp hm with rfl | hEq₂
        · rfl
        · exact False.elim (hne₂ (Finset.mem_singleton.mp hEq₂))
  rw [hins_eq_erase] at halloc₂
  rcases exists_pareto_perm_unenvied v X₂ with ⟨σ₂, s₂, hσ₂_le, hunenv₂⟩
  let X' : ι → Finset G := fun i => X₂ (σ₂ i)
  have halloc' : IsBundleAllocation (Finset.univ.erase r₂) X' := halloc₂.comp_perm σ₂
  have hefx' : IsEFX0 v X' := hefx₂.comp_perm_of_le σ₂ hσ₂_le
  have hdom'_r₂ : ∀ i : ι, v i r₂ ≤ bundleVal (v i) (X' i) :=
    fun i => le_trans (hdom₂_r₂ i) (hσ₂_le i)
  let p : ι := σ₂.symm s₁
  have hp_card : (X' p).card = 2 := by
    dsimp only [X', p]
    rw [σ₂.apply_symm_apply]
    exact hcard_X₂_s₁
  have hne_card : ∀ j : ι, j ≠ p → (X' j).card = 1 := by
    intro j hjp
    dsimp only [X']
    apply hcard_X₂_ne
    intro hEq
    apply hjp
    dsimp only [p]
    rw [← hEq, σ₂.symm_apply_apply]
  by_cases hex_unenv_sing :
      ∃ q : ι, q ≠ p ∧ ∀ i : ι, bundleVal (v i) (X' q) ≤ bundleVal (v i) (X' i)
  · left
    rcases hex_unenv_sing with ⟨q, hqp, hunenv_q⟩
    have hr₂_not_er : r₂ ∉ Finset.univ.erase r₂ := Finset.notMem_erase r₂ Finset.univ
    rcases isEFX0_insert_unenvied_of_card_le_one hv halloc' hefx' hunenv_q
        (le_of_eq (hne_card q hqp)) hr₂_not_er hdom'_r₂ with ⟨halloc_fin, hefx_fin⟩
    rw [Finset.insert_erase (Finset.mem_univ r₂)] at halloc_fin
    exact ⟨Function.update X' q (insert r₂ (X' q)), halloc_fin, hefx_fin⟩
  · right
    have hs₂_eq_p : s₂ = p := by
      by_contra hne
      exact hex_unenv_sing ⟨s₂, hne, hunenv₂⟩
    rw [hs₂_eq_p] at hunenv₂
    refine ⟨r₂, p, X', halloc', hefx', hdom'_r₂, hp_card, hne_card, hunenv₂, ?_⟩
    intro j hjp
    by_contra hnot_env
    push Not at hnot_env
    exact hex_unenv_sing ⟨j, hjp, hnot_env⟩

end SmallExcess

end TruthMines.AdditiveEFX
