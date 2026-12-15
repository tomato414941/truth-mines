/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Push

/-!
# Complete Strong EFX (`EFX₀`) Allocations for Nonnegative Additive Valuations: Foundations

This module formalizes the core model for **complete envy-free up to any item (`EFX₀`)** fair
division of indivisible goods under nonnegative additive valuations:

- `bundleVal u S`: additive value `∑ g ∈ S, u g` of bundle `S : Finset G`.
- `IsBundleAllocation S X` and `IsCompleteAllocation X`: pairwise-disjoint `ι`-indexed bundle
  partitions of a subset `S : Finset G` (respectively of `Finset.univ : Finset G`).
- `allocOfAssign a`: canonical complete bundle allocation induced by an item-to-agent assignment
  `a : G → ι`, together with the two-way correspondence `isCompleteAllocation_allocOfAssign` and
  `exists_assign_of_isCompleteAllocation`.
- `IsEFX0 v X`: strong zero-tolerant EFX (`∀ i j, ∀ g ∈ X j, v_i(X_j \ {g}) ≤ v_i(X_i)`,
  explicitly including zero-valued goods `v_i(g) = 0` among removable items), contrasted with
  positive-good `IsEFXPos v X` (`0 < v_i(g) → v_i(X_j \ {g}) ≤ v_i(X_i)`).
- `not_exists_complete_efx0_iff_exists_violation_cert`: exact equivalence between non-existence of
  a complete `EFX₀` allocation and existence of a finite per-assignment violation witness table
  `cert : (G → ι) → ι × ι × G`.
- `isEFX0_of_card_le_one` and `exists_complete_efx0_of_card_le`: every bundle-size-`≤ 1` allocation
  is `EFX₀` under nonnegative valuations, resolving `|G| ≤ |ι|` directly via injective assignments.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section CoreDefs

variable {ι G R : Type*}

/-- Additive bundle valuation `∑ g ∈ S, u g` of an item subset `S : Finset G`. -/
def bundleVal [AddCommMonoid R] (u : G → R) (S : Finset G) : R :=
  ∑ g ∈ S, u g

@[simp]
theorem bundleVal_empty [AddCommMonoid R] (u : G → R) :
    bundleVal u (∅ : Finset G) = 0 := by
  simp [bundleVal]

@[simp]
theorem bundleVal_singleton [AddCommMonoid R] (u : G → R) (g : G) :
    bundleVal u ({g} : Finset G) = u g := by
  simp [bundleVal]

theorem bundleVal_insert [DecidableEq G] [AddCommMonoid R] (u : G → R)
    {g : G} {S : Finset G} (hg : g ∉ S) :
    bundleVal u (insert g S) = u g + bundleVal u S := by
  simp [bundleVal, hg]

theorem bundleVal_erase_add [DecidableEq G] [AddCommMonoid R] (u : G → R)
    {g : G} {S : Finset G} (hg : g ∈ S) :
    bundleVal u (S.erase g) + u g = bundleVal u S := by
  unfold bundleVal
  exact Finset.sum_erase_add S u hg

/-- Nonnegative valuation profile (`∀ i g, 0 ≤ v i g`). -/
def IsNonnegProfile [Zero R] [LE R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 ≤ v i g

/-- Strictly positive valuation profile (`∀ i g, 0 < v i g`). -/
def IsPosProfile [Zero R] [LT R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 < v i g

/-- Subset-injective (tie-free) valuation profile (`v_i(A) = v_i(B) → A = B` for every agent `i`). -/
def IsBundleTieFree [AddCommMonoid R] (v : ι → G → R) : Prop :=
  ∀ i : ι, ∀ ⦃A B : Finset G⦄, bundleVal (v i) A = bundleVal (v i) B → A = B

theorem IsPosProfile.isNonnegProfile [Zero R] [PartialOrder R]
    {v : ι → G → R} (hpos : IsPosProfile v) : IsNonnegProfile v :=
  fun i g => le_of_lt (hpos i g)

theorem bundleVal_nonneg [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {u : G → R} (hu : ∀ g, 0 ≤ u g) (S : Finset G) :
    0 ≤ bundleVal u S :=
  Finset.sum_nonneg (fun g _ => hu g)

theorem bundleVal_mono [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {u : G → R} (hu : ∀ g, 0 ≤ u g)
    {A B : Finset G} (hAB : A ⊆ B) :
    bundleVal u A ≤ bundleVal u B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun g _ _ => hu g)

/-- `X : ι → Finset G` partitions the item subset `S : Finset G` into pairwise-disjoint bundles. -/
def IsBundleAllocation [Fintype ι] [DecidableEq G] (S : Finset G) (X : ι → Finset G) : Prop :=
  (∀ i j : ι, i ≠ j → Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = S

/-- A complete allocation partitions `Finset.univ : Finset G` across all agents `i : ι`. -/
def IsCompleteAllocation [Fintype ι] [Fintype G] [DecidableEq G] (X : ι → Finset G) : Prop :=
  IsBundleAllocation (Finset.univ : Finset G) X

/-- Canonical complete bundle allocation induced by an item assignment `a : G → ι`. -/
def allocOfAssign [Fintype G] [DecidableEq ι] (a : G → ι) (i : ι) : Finset G :=
  Finset.univ.filter (fun g => a g = i)

@[simp]
theorem mem_allocOfAssign [Fintype G] [DecidableEq ι] (a : G → ι) (i : ι) (g : G) :
    g ∈ allocOfAssign a i ↔ a g = i := by
  simp [allocOfAssign]

theorem isCompleteAllocation_allocOfAssign [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] (a : G → ι) :
    IsCompleteAllocation (allocOfAssign a) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    rw [mem_allocOfAssign] at hgi hgj
    exact hij (hgi.symm.trans hgj)
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_allocOfAssign, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨a g, rfl⟩⟩

theorem exists_assign_of_isCompleteAllocation [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] {X : ι → Finset G} (hX : IsCompleteAllocation X) :
    ∃ a : G → ι, allocOfAssign a = X := by
  have hex : ∀ g : G, ∃ i : ι, g ∈ X i := by
    intro g
    have hmem : g ∈ Finset.univ.biUnion X := by
      rw [hX.2]
      exact Finset.mem_univ g
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hgi⟩
    exact ⟨i, hgi⟩
  choose a ha using hex
  refine ⟨a, ?_⟩
  funext i
  ext g
  rw [mem_allocOfAssign]
  constructor
  · rintro rfl
    exact ha g
  · intro hgi
    by_contra hne
    exact Finset.disjoint_left.mp (hX.1 (a g) i hne) (ha g) hgi

/-- **Strong Zero-Tolerant EFX (`EFX₀`)**:
For every pair of agents `i, j` and *every* good `g ∈ X j` (including zero-valued goods
`v i g = 0`), removing `g` from `X j` eliminates `i`'s envy toward `j`. -/
def IsEFX0 [DecidableEq G] [AddCommMonoid R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

/-- **Positive-Good EFX (`EFX₊`)**:
Envy disappears after removing any good `g ∈ X j` of strictly positive value to `i` (`0 < v i g`). -/
def IsEFXPos [DecidableEq G] [AddCommMonoid R] [LT R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, 0 < v i g → bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

theorem IsEFX0.isEFXPos [DecidableEq G] [AddCommMonoid R] [LT R] [LE R]
    {v : ι → G → R} {X : ι → Finset G} (h : IsEFX0 v X) : IsEFXPos v X :=
  fun i j g hg _ => h i j g hg

theorem isEFX0_iff_isEFXPos_of_isPosProfile [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    {v : ι → G → R} (hpos : IsPosProfile v) (X : ι → Finset G) :
    IsEFX0 v X ↔ IsEFXPos v X :=
  ⟨IsEFX0.isEFXPos, fun h i j g hg => h i j g hg (hpos i g)⟩

theorem isBundleAllocation_empty [Fintype ι] [DecidableEq G] :
    IsBundleAllocation (∅ : Finset G) (fun _ : ι => (∅ : Finset G)) := by
  refine ⟨fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
  ext g
  simp

theorem isEFX0_empty [DecidableEq G] [AddCommMonoid R] [Preorder R]
    (v : ι → G → R) : IsEFX0 v (fun _ : ι => (∅ : Finset G)) := by
  intro _ _ g hg
  exact False.elim (Finset.notMem_empty g hg)

/-- Every allocation in which each agent receives at most one item is automatically `EFX₀`
under any nonnegative valuation profile. -/
theorem isEFX0_of_card_le_one [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {v : ι → G → R} (hv : IsNonnegProfile v)
    {X : ι → Finset G} (hcard : ∀ j : ι, (X j).card ≤ 1) :
    IsEFX0 v X := by
  intro i j g hg
  have hsub : (X j).erase g = ∅ := by
    have hc : ((X j).erase g).card = 0 := by
      have h1 := Finset.card_erase_of_mem hg
      have h2 := hcard j
      omega
    exact Finset.card_eq_zero.mp hc
  rw [hsub, bundleVal_empty]
  exact bundleVal_nonneg (hv i) (X i)

/-- Whenever `|G| ≤ |ι|`, a complete `EFX₀` allocation exists for every nonnegative additive
valuation profile by assigning at most one good to each agent. -/
theorem exists_complete_efx0_of_card_le [Fintype ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {v : ι → G → R} (hv : IsNonnegProfile v)
    (hle : Fintype.card G ≤ Fintype.card ι) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  rcases Function.Embedding.nonempty_of_card_le hle with ⟨emb⟩
  refine ⟨allocOfAssign emb, isCompleteAllocation_allocOfAssign emb, ?_⟩
  apply isEFX0_of_card_le_one hv
  intro j
  refine Finset.card_le_one.mpr ?_
  intro g₁ hg₁ g₂ hg₂
  rw [mem_allocOfAssign] at hg₁ hg₂
  exact emb.injective (hg₁.trans hg₂.symm)

/-- **Exact Counterexample Violation-Certificate Equivalence**:
A valuation profile `v` over a linear order `R` admits *no* complete `EFX₀` allocation if and only
if there exists a finite witness map `cert : (G → ι) → ι × ι × G` certifying on every assignment
`a : G → ι` a strict `EFX₀` violation `(i, j, g)` with `a g = j` and
`bundleVal (v i) (allocOfAssign a i) < bundleVal (v i) ((allocOfAssign a j).erase g)`. -/
theorem not_exists_complete_efx0_iff_exists_violation_cert
    [Fintype ι] [Fintype G] [DecidableEq ι] [DecidableEq G]
    [AddCommMonoid R] [LinearOrder R] (v : ι → G → R) :
    ¬ (∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X) ↔
      ∃ cert : (G → ι) → ι × ι × G,
        ∀ a : G → ι,
          a (cert a).2.2 = (cert a).2.1 ∧
            bundleVal (v (cert a).1) (allocOfAssign a (cert a).1) <
              bundleVal (v (cert a).1) ((allocOfAssign a (cert a).2.1).erase (cert a).2.2) := by
  constructor
  · intro hno
    have hall : ∀ a : G → ι, ∃ w : ι × ι × G,
        a w.2.2 = w.2.1 ∧
          bundleVal (v w.1) (allocOfAssign a w.1) <
            bundleVal (v w.1) ((allocOfAssign a w.2.1).erase w.2.2) := by
      intro a
      have hnot : ¬ IsEFX0 v (allocOfAssign a) := fun hefx =>
        hno ⟨allocOfAssign a, isCompleteAllocation_allocOfAssign a, hefx⟩
      unfold IsEFX0 at hnot
      push Not at hnot
      rcases hnot with ⟨i, j, g, hgj, hlt⟩
      rw [mem_allocOfAssign] at hgj
      exact ⟨(i, j, g), hgj, hlt⟩
    choose cert hcert using hall
    exact ⟨cert, hcert⟩
  · rintro ⟨cert, hcert⟩ ⟨X, hXcomp, hXefx⟩
    rcases exists_assign_of_isCompleteAllocation hXcomp with ⟨a, rfl⟩
    rcases hcert a with ⟨hag, hlt⟩
    have hmem : (cert a).2.2 ∈ allocOfAssign a (cert a).2.1 :=
      (mem_allocOfAssign a _ _).mpr hag
    exact not_le_of_gt hlt (hXefx (cert a).1 (cert a).2.1 (cert a).2.2 hmem)

end CoreDefs

end TruthMines.AdditiveEFX
