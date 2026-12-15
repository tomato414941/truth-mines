/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Find

/-!
# Pareto-Dominating Bundle Permutations, Envy-Cycle Elimination, and Comonotone Complete `EFX₀`

This module formalizes directed envy-cycle elimination via Pareto-dominating bundle permutations
and proves unconditional complete strong `EFX₀` existence across arbitrary numbers of agents and
goods whenever agents share a weak ordinal item ranking:

1. **Bundle Permutation & Pareto Improvement (`IsBundleAllocation.comp_perm`,
   `IsEFX0.comp_perm_of_le`)**:
   Reassigning bundles along any `σ : Equiv.Perm ι` under which every agent weakly improves
   (`∀ i, v_i(X_i) ≤ v_i(X_{σ(i)})`) preserves `IsBundleAllocation`, `IsCompleteAllocation`, and
   `IsEFX0`.
2. **Acyclic Envy-Source Existence (`exists_pareto_perm_unenvied`)**:
   Maximizing social welfare `∑ i, v_i(X_{σ(i)})` over the finite nonempty set of Pareto-dominating
   permutations `σ : Equiv.Perm ι` produces a Pareto-dominating bundle reassignment `X ∘ σ` that
   admits an unenvied agent `s : ι` (`∀ i, v_i(X_{σ(s)}) ≤ v_i(X_{σ(i)})`); any residual universal
   envy would generate a minimal-period envy cycle whose inverse rotation strictly increases
   welfare inside the Pareto-dominating set.
3. **Unconditional Complete `EFX₀` for Comonotone & Identical Nonnegative Valuations
   (`exists_complete_efx0_of_comonotone`, `exists_complete_efx0_of_identical`)**:
   Whenever all agents share a common non-increasing item ordering (allowing arbitrary ties and
   zero-valued goods), iterative unenvied-agent insertion constructs a complete strong `EFX₀`
   allocation for every finite agent set `ι` (`[Nonempty ι]`) and every finite good set `G`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section EnvyCycleElimination

variable {ι G R : Type*}

theorem IsBundleAllocation.comp_perm [Fintype ι] [DecidableEq G]
    {S : Finset G} {X : ι → Finset G} (hX : IsBundleAllocation S X) (σ : Equiv.Perm ι) :
    IsBundleAllocation S (fun i => X (σ i)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact hX.1 (σ i) (σ j) (fun hEq => hij (σ.injective hEq))
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hgi⟩
      rw [← hX.2]
      exact Finset.mem_biUnion.mpr ⟨σ i, Finset.mem_univ _, hgi⟩
    · intro hgS
      rw [← hX.2] at hgS
      rcases Finset.mem_biUnion.mp hgS with ⟨k, _, hgk⟩
      exact ⟨σ.symm k, by simpa using hgk⟩

theorem IsEFX0.comp_perm_of_le [DecidableEq G] [AddCommMonoid R] [Preorder R]
    {v : ι → G → R} {X : ι → Finset G} (hefx : IsEFX0 v X)
    (σ : Equiv.Perm ι) (hle : ∀ i : ι, bundleVal (v i) (X i) ≤ bundleVal (v i) (X (σ i))) :
    IsEFX0 v (fun i => X (σ i)) := by
  intro i j g hg
  exact le_trans (hefx i (σ j) g hg) (hle i)

/-- **Pareto-Dominating Envy-Cycle Elimination Theorem**:
For every bundle profile `X : ι → Finset G` on a finite nonempty agent set `ι`, there exists a
bundle permutation `σ : Equiv.Perm ι` and an unenvied agent `s : ι` such that every agent weakly
prefers `X (σ i)` to `X i` and no agent envies `X (σ s)`. -/
theorem exists_pareto_perm_unenvied [Fintype ι] [Nonempty ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (v : ι → G → R) (X : ι → Finset G) :
    ∃ (σ : Equiv.Perm ι) (s : ι),
      (∀ i : ι, bundleVal (v i) (X i) ≤ bundleVal (v i) (X (σ i))) ∧
        (∀ i : ι, bundleVal (v i) (X (σ s)) ≤ bundleVal (v i) (X (σ i))) := by
  let P : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ => ∀ i : ι, bundleVal (v i) (X i) ≤ bundleVal (v i) (X (σ i)))
  have hP_ne : P.Nonempty :=
    ⟨Equiv.refl ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_refl _⟩⟩
  let W : Equiv.Perm ι → R := fun σ => ∑ i : ι, bundleVal (v i) (X (σ i))
  rcases Finset.exists_max_image P W hP_ne with ⟨σ, hσP, hσmax⟩
  have hσ_le : ∀ i : ι, bundleVal (v i) (X i) ≤ bundleVal (v i) (X (σ i)) :=
    (Finset.mem_filter.mp hσP).2
  by_cases hex_s : ∃ s : ι, ∀ i : ι, bundleVal (v i) (X (σ s)) ≤ bundleVal (v i) (X (σ i))
  · rcases hex_s with ⟨s, hs⟩
    exact ⟨σ, s, hσ_le, hs⟩
  · exfalso
    push Not at hex_s
    choose f hf using hex_s
    let i₀ : ι := Classical.arbitrary ι
    have hex_per : ∃ L : ℕ, 1 ≤ L ∧ ∃ u : ι, f^[L] u = u := by
      have hnot_inj : ¬ Function.Injective (fun k : Fin (Fintype.card ι + 1) => f^[k.val] i₀) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        simp at hle
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨a, b, hEq, hab⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, f^[a.val] i₀, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hEq]
      · refine ⟨a.val - b.val, by omega, f^[b.val] i₀, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hEq]
    let L : ℕ := Nat.find hex_per
    have hL_spec := Nat.find_spec hex_per
    have hL_pos : 1 ≤ L := hL_spec.1
    rcases hL_spec.2 with ⟨u, hu⟩
    have hiter_inj : ∀ {p q : ℕ}, p < L → q < L → f^[p] u = f^[q] u → p = q := by
      intro p q hp hq hpq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper' : f^[L - q + p] u = u := by
          calc
            f^[L - q + p] u = f^[L - q] (f^[p] u) := Function.iterate_add_apply f (L - q) p u
            _ = f^[L - q] (f^[q] u) := by rw [hpq]
            _ = f^[L - q + q] u := (Function.iterate_add_apply f (L - q) q u).symm
            _ = f^[L] u := by rw [Nat.sub_add_cancel (le_of_lt hq)]
            _ = u := hu
        have hltL : L - q + p < L := by omega
        exact Nat.find_min hex_per hltL ⟨by omega, u, hper'⟩
      · have hper' : f^[L - p + q] u = u := by
          calc
            f^[L - p + q] u = f^[L - p] (f^[q] u) := Function.iterate_add_apply f (L - p) q u
            _ = f^[L - p] (f^[p] u) := by rw [hpq]
            _ = f^[L - p + p] u := (Function.iterate_add_apply f (L - p) p u).symm
            _ = f^[L] u := by rw [Nat.sub_add_cancel (le_of_lt hp)]
            _ = u := hu
        have hltL : L - p + q < L := by omega
        exact Nat.find_min hex_per hltL ⟨by omega, u, hper'⟩
    let C : Finset ι := (Finset.range L).image (fun k => f^[k] u)
    have hf_maps : ∀ z ∈ C, f z ∈ C := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk_r, rfl⟩
      have hk : k < L := Finset.mem_range.mp hk_r
      by_cases hk1 : k + 1 < L
      · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1, ?_⟩
        exact Function.iterate_succ_apply' f k u
      · have hkeq : k + 1 = L := by omega
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        calc
          f^[0] u = u := rfl
          _ = f^[L] u := hu.symm
          _ = f^[k + 1] u := by rw [hkeq]
          _ = f (f^[k] u) := Function.iterate_succ_apply' f k u
    have hf_inj_C : ∀ {z₁ z₂ : ι}, z₁ ∈ C → z₂ ∈ C → f z₁ = f z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hfz
      rcases Finset.mem_image.mp hz₁ with ⟨p, hp_r, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨q, hq_r, rfl⟩
      have hp : p < L := Finset.mem_range.mp hp_r
      have hq : q < L := Finset.mem_range.mp hq_r
      have hp1 : f^[p + 1] u = f (f^[p] u) := Function.iterate_succ_apply' f p u
      have hq1 : f^[q + 1] u = f (f^[q] u) := Function.iterate_succ_apply' f q u
      by_cases hpL : p + 1 < L <;> by_cases hqL : q + 1 < L
      · have heq := hiter_inj hpL hqL (by rw [hp1, hq1, hfz])
        have hpq : p = q := by omega
        rw [hpq]
      · have hqe : q + 1 = L := by omega
        have h0 : f^[p + 1] u = f^[0] u := by
          rw [hp1, hfz, ← hq1, hqe, hu]
          rfl
        have heq := hiter_inj hpL (by omega) h0
        omega
      · have hpe : p + 1 = L := by omega
        have h0 : f^[0] u = f^[q + 1] u := by
          calc
            f^[0] u = u := rfl
            _ = f^[L] u := hu.symm
            _ = f^[p + 1] u := by rw [hpe]
            _ = f (f^[p] u) := hp1
            _ = f (f^[q] u) := hfz
            _ = f^[q + 1] u := hq1.symm
        have heq := hiter_inj (by omega) hqL h0
        omega
      · have hpq_eq : p = q := by omega
        rw [hpq_eq]
    let φ : ι → ι := fun y => if y ∈ C then f y else y
    have hφ_inj : Function.Injective φ := by
      intro y₁ y₂ hy
      by_cases h₁ : y₁ ∈ C <;> by_cases h₂ : y₂ ∈ C
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact hf_inj_C h₁ h₂ hy
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact False.elim (h₂ (hy ▸ hf_maps y₁ h₁))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact False.elim (h₁ (hy.symm ▸ hf_maps y₂ h₂))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hy
        exact hy
    let eφ : Equiv.Perm ι := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    let τ : Equiv.Perm ι := eφ.symm
    have hτ_le : ∀ w : ι, bundleVal (v w) (X (σ w)) ≤ bundleVal (v w) (X (σ (τ w))) := by
      intro w
      have heφ : φ (τ w) = w := eφ.apply_symm_apply w
      by_cases hwC : τ w ∈ C
      · simp only [φ, hwC, ↓reduceIte] at heφ
        have hlt := hf (τ w)
        rw [heφ] at hlt
        exact le_of_lt hlt
      · simp only [φ, hwC, ↓reduceIte] at heφ
        rw [heφ]
    have huC : u ∈ C :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hfuC : f u ∈ C := hf_maps u huC
    have hτ_fu : τ (f u) = u := by
      apply eφ.injective
      have h1 : eφ (τ (f u)) = f u := eφ.apply_symm_apply (f u)
      have h2 : eφ u = f u := by simp [eφ, φ, huC]
      exact h1.trans h2.symm
    have hτ_strict : bundleVal (v (f u)) (X (σ (f u))) < bundleVal (v (f u)) (X (σ (τ (f u)))) := by
      rw [hτ_fu]
      exact hf u
    let σ' : Equiv.Perm ι := τ.trans σ
    have hσ'P : σ' ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => le_trans (hσ_le i) (hτ_le i)⟩
    have hW_lt : W σ < W σ' :=
      Finset.sum_lt_sum (fun i _ => hτ_le i) ⟨f u, Finset.mem_univ _, hτ_strict⟩
    exact not_lt_of_ge (hσmax σ' hσ'P) hW_lt

/-- Unenvied-agent single-item insertion preserves `IsBundleAllocation` and `IsEFX0` whenever the
new item `g₀` is at most as valuable to every agent as every item already inside `X s`. -/
theorem isEFX0_insert_unenvied [Fintype ι] [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v)
    {S : Finset G} {X : ι → Finset G} (halloc : IsBundleAllocation S X) (hefx : IsEFX0 v X)
    {s : ι} (hunenv : ∀ i : ι, bundleVal (v i) (X s) ≤ bundleVal (v i) (X i))
    {g₀ : G} (hg₀ : g₀ ∉ S)
    (hsmall : ∀ i : ι, ∀ h ∈ X s, v i g₀ ≤ v i h) :
    IsBundleAllocation (insert g₀ S) (Function.update X s (insert g₀ (X s))) ∧
      IsEFX0 v (Function.update X s (insert g₀ (X s))) := by
  let X' : ι → Finset G := Function.update X s (insert g₀ (X s))
  have hnot_mem : ∀ j : ι, g₀ ∉ X j := by
    intro j hj
    apply hg₀
    rw [← halloc.2]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  have halloc' : IsBundleAllocation (insert g₀ S) X' := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases his : i = s
      · subst his
        have hjs : j ≠ i := hij.symm
        simp only [X', Function.update_self, Function.update_of_ne hjs]
        exact Finset.disjoint_insert_left.mpr ⟨hnot_mem j, halloc.1 i j hij⟩
      · by_cases hjs : j = s
        · subst hjs
          simp only [X', Function.update_self, Function.update_of_ne his]
          exact Finset.disjoint_insert_right.mpr ⟨hnot_mem i, halloc.1 i j hij⟩
        · simp only [X', Function.update_of_ne his, Function.update_of_ne hjs]
          exact halloc.1 i j hij
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, hgi⟩
        by_cases his : i = s
        · subst his
          simp only [X', Function.update_self, Finset.mem_insert] at hgi
          rcases hgi with rfl | hgs
          · exact Or.inl rfl
          · refine Or.inr ?_
            rw [← halloc.2]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hgs⟩
        · simp only [X', Function.update_of_ne his] at hgi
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
      simp only [X', Function.update_self]
      rw [bundleVal_insert (v i) (hnot_mem i)]
      exact le_add_of_nonneg_left (hv i g₀)
    · simp [X', his]
  intro i j g hgj
  by_cases hjs : j = s
  · subst hjs
    simp only [Function.update_self] at hgj ⊢
    rcases Finset.mem_insert.mp hgj with rfl | hgs
    · rw [Finset.erase_insert (hnot_mem j)]
      exact le_trans (hunenv i) (hown_ge i)
    · have hgne : g ≠ g₀ := fun hEq => hnot_mem j (hEq ▸ hgs)
      have her_eq : (insert g₀ (X j)).erase g = insert g₀ ((X j).erase g) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzg, rfl | hzj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzg, hzj⟩
        · rintro (rfl | ⟨hzg, hzj⟩)
          · exact ⟨hgne.symm, Or.inl rfl⟩
          · exact ⟨hzg, Or.inr hzj⟩
      rw [her_eq, bundleVal_insert (v i) (fun hm => hnot_mem j (Finset.erase_subset g (X j) hm))]
      have hadd := bundleVal_erase_add (v i) hgs
      have hle1 : v i g₀ + bundleVal (v i) ((X j).erase g) ≤
          bundleVal (v i) ((X j).erase g) + v i g := by
        rw [add_comm (v i g₀)]
        exact add_le_add_right (hsmall i g hgs) _
      rw [hadd] at hle1
      exact le_trans hle1 (le_trans (hunenv i) (hown_ge i))
  · simp only [Function.update_of_ne hjs] at hgj ⊢
    exact le_trans (hefx i j g hgj) (hown_ge i)

/-- **Unconditional Complete `EFX₀` Existence for Comonotone (Identical-Ordering) Valuations**:
If all agents `i : ι` (`[Nonempty ι]`) share a weak non-increasing ordering `e : Fin m ≃ G` of the
goods (`a ≤ b → v i (e b) ≤ v i (e a)`, allowing arbitrary ties and zero-valued goods), a complete
strong `EFX₀` allocation exists. -/
theorem exists_complete_efx0_of_comonotone [Fintype ι] [Nonempty ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (hv : IsNonnegProfile v) {m : ℕ} (e : Fin m ≃ G)
    (hmono : ∀ i : ι, ∀ a b : Fin m, a ≤ b → v i (e b) ≤ v i (e a)) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  let prefSet : ℕ → Finset G := fun k =>
    (Finset.univ.filter (fun r : Fin m => r.val < k)).image e
  suffices hstep : ∀ k : ℕ, k ≤ m →
      ∃ X : ι → Finset G, IsBundleAllocation (prefSet k) X ∧ IsEFX0 v X by
    rcases hstep m (le_refl m) with ⟨X, halloc, hefx⟩
    have hfull : prefSet m = Finset.univ := by
      ext g
      simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨e.symm g, (e.symm g).isLt, e.apply_symm_apply g⟩⟩
    rw [hfull] at halloc
    exact ⟨X, halloc, hefx⟩
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : prefSet 0 = ∅ := by
      ext g
      simp [prefSet]
    rw [h0]
    exact ⟨fun _ => ∅, isBundleAllocation_empty, isEFX0_empty v⟩
  | succ k ih =>
    intro hk1
    have hk : k < m := by omega
    rcases ih (le_of_lt hk) with ⟨X, halloc, hefx⟩
    rcases exists_pareto_perm_unenvied v X with ⟨σ, s, hσ_le, hunenv⟩
    let X' : ι → Finset G := fun i => X (σ i)
    have halloc' : IsBundleAllocation (prefSet k) X' := halloc.comp_perm σ
    have hefx' : IsEFX0 v X' := hefx.comp_perm_of_le σ hσ_le
    let r_k : Fin m := ⟨k, hk⟩
    have hgk_not : e r_k ∉ prefSet k := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, hr, hEq⟩
      have hre : r = r_k := e.injective hEq
      have hlt : r.val < k := (Finset.mem_filter.mp hr).2
      rw [hre] at hlt
      exact Nat.lt_irrefl k hlt
    have hsmall : ∀ i : ι, ∀ h ∈ X' s, v i (e r_k) ≤ v i h := by
      intro i h hmem_s
      have hmem_pref : h ∈ prefSet k := by
        rw [← halloc'.2]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hmem_s⟩
      rcases Finset.mem_image.mp hmem_pref with ⟨r, hr, rfl⟩
      have hlt : r.val < k := (Finset.mem_filter.mp hr).2
      exact hmono i r r_k (Fin.le_iff_val_le_val.mpr (le_of_lt hlt))
    rcases isEFX0_insert_unenvied hv halloc' hefx' hunenv hgk_not hsmall with ⟨ha_next, he_next⟩
    have hpref_succ : insert (e r_k) (prefSet k) = prefSet (k + 1) := by
      ext g
      simp only [prefSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact ⟨r_k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        by_cases hre : r.val = k
        · left
          exact congrArg e (Fin.ext hre)
        · right
          exact ⟨r, by omega, rfl⟩
    rw [hpref_succ] at ha_next
    exact ⟨Function.update X' s (insert (e r_k) (X' s)), ha_next, he_next⟩

/-- **Unconditional Complete `EFX₀` Existence for Identical Nonnegative Additive Valuations**:
Whenever all agents share a common nonnegative item valuation `u : G → R`, a complete strong
`EFX₀` allocation exists for arbitrary finite `ι` (`[Nonempty ι]`) and `G`. -/
theorem exists_complete_efx0_of_identical [Fintype ι] [Nonempty ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {v : ι → G → R} (u : G → R) (hu : ∀ g : G, 0 ≤ u g) (hident : ∀ i g, v i g = u g) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  have hv : IsNonnegProfile v := fun i g => hident i g ▸ hu g
  let e₀ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let π : Equiv.Perm (Fin (Fintype.card G)) :=
    Tuple.sort (OrderDual.toDual ∘ u ∘ e₀)
  let e : Fin (Fintype.card G) ≃ G := π.trans e₀
  apply exists_complete_efx0_of_comonotone hv e
  intro i a b hab
  rw [hident i (e b), hident i (e a)]
  have hsort :
      OrderDual.toDual (u (e₀ (π a))) ≤ OrderDual.toDual (u (e₀ (π b))) :=
    Tuple.monotone_sort (OrderDual.toDual ∘ u ∘ e₀) hab
  exact hsort

end EnvyCycleElimination

end TruthMines.AdditiveEFX
