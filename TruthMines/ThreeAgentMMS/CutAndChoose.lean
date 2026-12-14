/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ThreeAgentMMS.OrderedReduction

/-!
# Cut-and-Choose, Asymmetric 3-to-2 Reductions, and Valid Ordered Reductions

This module establishes core structural reductions for 2- and 3-agent additive MMS fair division
(both goods and chores):

1. **Exact 2-Agent MMS (`exists_exact_mms_two_goods`, `exists_exact_mms_two_chores`)**:
   Standard cut-and-choose guarantees full `1`-MMS allocations for two additive agents.
2. **Asymmetric 3-to-2 Lone-Bundle Reduction (`exists_three_agent_of_bundle_goods`,
   `exists_three_agent_of_bundle_chores`)**:
   To allocate `M` among three agents `(π 0, π 1, π 2)` at thresholds `(t₀, t₁, t₂)`, it suffices
   to exhibit a bundle `S` worth `≥ t₀` (resp. `≤ t₀`) to recipient `π 0` such that:
   - chooser `π 2` has remaining total `bundleVal (Finset.univ \ S) ≥ 2 * t₂` (resp. `≤ 2 * t₂`),
     and
   - *only* cutter `π 1` needs a 2-way split `X ⊆ Finset.univ \ S` with both halves `≥ t₁`
     (resp. `≤ t₁`).
3. **Non-Unanimous Divider Theorem (`exists_three_agent_of_distinct_bundles_goods`,
   `exists_three_agent_of_distinct_bundles_chores`)**:
   If a divider `π 0` has a 3-partition `P` with all bundles `≥ t₀` (resp. `≤ t₀`) and the other
   two agents find two *distinct* bundles `P a` and `P b` (`a ≠ b`) acceptable, then permuting `P`
   satisfies all three agents simultaneously.
4. **Ordered Valid 3-Agent Reductions R1 (`{0}`) and R2 (`{2, 3}`)**:
   Removing `{0}` (`twoWaySplit_compl_singleton`) or `{2, 3}` (`twoWaySplit_compl_pair_two_three`)
   from any 3-agent MMS partition of an antitone nonnegative valuation `w : Fin m → ℝ` preserves
   a 2-partition of the remaining items in which *both* bundles still have value `≥ μ`. Hence on
   any irreducible ordered 3-agent goods instance (`α ≤ 1`), `v i 0 < α * μ_i` and
   `v i 2 + v i 3 < α * μ_i` for every agent `i : Fin 3`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ThreeAgentMMS

section TwoAgentCutAndChoose

/-- Permuting the bundles of an `n`-partition by `τ : Equiv.Perm (Fin n)` preserves `IsPartition`. -/
lemma isPartition_comp_perm {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}
    {P : Fin n → Finset M} (hP : IsPartition n P) (τ : Equiv.Perm (Fin n)) :
    IsPartition n (fun i => P (τ i)) := by
  refine ⟨fun i j hij => hP.1 (τ i) (τ j) (τ.injective.ne hij), ?_⟩
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases hP.exists_mem e with ⟨k, hk⟩
  exact ⟨τ.symm k, by simpa using hk⟩

/-- **Exact 2-Agent Maximin Share for Additive Goods** (Cut-and-Choose). -/
theorem exists_exact_mms_two_goods {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 2 → M → ℝ) :
    ∃ A : Fin 2 → Finset M, IsAlphaMMSGoods 1 v A := by
  have h2 : 0 < 2 := by decide
  rcases exists_isPartition_maximinShare h2 (v 0) with ⟨P, hP, _, hP0⟩
  have hsum1 : bundleVal (v 1) (P 0) + bundleVal (v 1) (P 1) = ∑ e : M, v 1 e := by
    simpa [Fin.sum_univ_two] using sum_bundleVal_of_isPartition hP (v 1)
  have hps1 : maximinShare 2 (v 1) ≤ (∑ e : M, v 1 e) / 2 := by
    simpa [proportionalShare] using maximinShare_le_proportionalShare h2 (v 1)
  by_cases h1 : maximinShare 2 (v 1) ≤ bundleVal (v 1) (P 1)
  · refine ⟨P, hP, fun i => ?_⟩
    fin_cases i
    · simpa using hP0 0
    · simpa using h1
  · have h0 : maximinShare 2 (v 1) ≤ bundleVal (v 1) (P 0) := by linarith
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    refine ⟨fun i => P (τ i), isPartition_comp_perm hP τ, fun i => ?_⟩
    fin_cases i
    · simpa [τ] using hP0 1
    · simpa [τ] using h0

/-- **Exact 2-Agent Minimax Share for Additive Chores** (Cut-and-Choose). -/
theorem exists_exact_mms_two_chores {M : Type*} [Fintype M] [DecidableEq M]
    (c : Fin 2 → M → ℝ) :
    ∃ A : Fin 2 → Finset M, IsBetaMMSChores 1 c A := by
  have h2 : 0 < 2 := by decide
  rcases exists_isPartition_minimaxShare h2 (c 0) with ⟨P, hP, _, hP0⟩
  have hsum1 : bundleVal (c 1) (P 0) + bundleVal (c 1) (P 1) = ∑ e : M, c 1 e := by
    simpa [Fin.sum_univ_two] using sum_bundleVal_of_isPartition hP (c 1)
  have hps1 : (∑ e : M, c 1 e) / 2 ≤ minimaxShare 2 (c 1) := by
    simpa [proportionalShare] using proportionalShare_le_minimaxShare h2 (c 1)
  by_cases h1 : bundleVal (c 1) (P 1) ≤ minimaxShare 2 (c 1)
  · refine ⟨P, hP, fun i => ?_⟩
    fin_cases i
    · simpa using hP0 0
    · simpa using h1
  · have h0 : bundleVal (c 1) (P 0) ≤ minimaxShare 2 (c 1) := by linarith
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    refine ⟨fun i => P (τ i), isPartition_comp_perm hP τ, fun i => ?_⟩
    fin_cases i
    · simpa [τ] using hP0 1
    · simpa [τ] using h0

end TwoAgentCutAndChoose

section ThreeAgentAsymmetricReduction

/-- Construct a 3-partition assigning three pairwise disjoint covering sets `(S₀, S₁, S₂)` to
`(π 0, π 1, π 2)`. -/
def tripleRolePartition {M : Type*} (π : Equiv.Perm (Fin 3))
    (S₀ S₁ S₂ : Finset M) : Fin 3 → Finset M :=
  fun i =>
    match π.symm i with
    | 0 => S₀
    | 1 => S₁
    | 2 => S₂

@[simp]
lemma tripleRolePartition_apply_zero {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 0) = S₀ := by
  simp [tripleRolePartition]

@[simp]
lemma tripleRolePartition_apply_one {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 1) = S₁ := by
  simp [tripleRolePartition]

@[simp]
lemma tripleRolePartition_apply_two {M : Type*} (π : Equiv.Perm (Fin 3)) (S₀ S₁ S₂ : Finset M) :
    tripleRolePartition π S₀ S₁ S₂ (π 2) = S₂ := by
  simp [tripleRolePartition]

lemma isPartition_tripleRolePartition {M : Type*} [Fintype M] [DecidableEq M]
    (π : Equiv.Perm (Fin 3)) {S₀ S₁ S₂ : Finset M}
    (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂) (h12 : Disjoint S₁ S₂)
    (hU : S₀ ∪ S₁ ∪ S₂ = Finset.univ) :
    IsPartition 3 (tripleRolePartition π S₀ S₁ S₂) := by
  let B : Fin 3 → Finset M := fun
    | 0 => S₀
    | 1 => S₁
    | 2 => S₂
  have hB : IsPartition 3 B := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · exact h01.symm
      · exact absurd rfl hij
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact absurd rfl hij
    · ext e
      have he : e ∈ S₀ ∪ S₁ ∪ S₂ := by rw [hU]; exact Finset.mem_univ e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_union.mp he with h01e | h2e
      · rcases Finset.mem_union.mp h01e with h0e | h1e
        · exact ⟨0, h0e⟩
        · exact ⟨1, h1e⟩
      · exact ⟨2, h2e⟩
  have heq : tripleRolePartition π S₀ S₁ S₂ = fun i => B (π.symm i) := by
    funext i
    simp only [tripleRolePartition]
    generalize π.symm i = k
    fin_cases k <;> rfl
  rw [heq]
  exact isPartition_comp_perm hB π.symm

/-- Decomposing `Finset.univ` into `S`, `X ⊆ Finset.univ \ S`, and `(Finset.univ \ S) \ X`. -/
lemma disjoint_cover_of_subset_compl {M : Type*} [Fintype M] [DecidableEq M]
    {S X : Finset M} (hX : X ⊆ Finset.univ \ S) :
    let Y := (Finset.univ \ S) \ X
    Disjoint S X ∧ Disjoint S Y ∧ Disjoint X Y ∧ S ∪ X ∪ Y = Finset.univ := by
  intro Y
  have hSX : Disjoint S X :=
    (Finset.sdiff_disjoint (s := S) (t := Finset.univ)).symm.mono_right hX
  have hSY : Disjoint S Y :=
    (Finset.sdiff_disjoint (s := S) (t := Finset.univ)).symm.mono_right Finset.sdiff_subset
  have hXY : Disjoint X Y := (Finset.sdiff_disjoint (s := X) (t := Finset.univ \ S)).symm
  have hXY_union : X ∪ Y = Finset.univ \ S := Finset.union_sdiff_of_subset hX
  have hU : S ∪ X ∪ Y = Finset.univ := by
    rw [Finset.union_assoc, hXY_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  exact ⟨hSX, hSY, hXY, hU⟩

/-- **Asymmetric 3-to-2 Lone-Bundle Allocation Theorem (Goods)**:
Given roles `π : Equiv.Perm (Fin 3)` (`π 0` recipient, `π 1` cutter, `π 2` chooser), thresholds
`t : Fin 3 → ℝ`, a bundle `S`, and `X ⊆ Finset.univ \ S` such that:
- `t (π 0) ≤ bundleVal (v (π 0)) S`,
- `t (π 1) ≤ bundleVal (v (π 1)) X` and `t (π 1) ≤ bundleVal (v (π 1)) ((Finset.univ \ S) \ X)`,
- `2 * t (π 2) ≤ bundleVal (v (π 2)) (Finset.univ \ S)`,
there exists a 3-partition `A` with `∀ i : Fin 3, t i ≤ bundleVal (v i) (A i)`. -/
theorem exists_three_agent_of_bundle_goods {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {S X : Finset M} (hX : X ⊆ Finset.univ \ S)
    (hrec : t (π 0) ≤ bundleVal (v (π 0)) S)
    (hcutX : t (π 1) ≤ bundleVal (v (π 1)) X)
    (hcutY : t (π 1) ≤ bundleVal (v (π 1)) ((Finset.univ \ S) \ X))
    (hcho : 2 * t (π 2) ≤ bundleVal (v (π 2)) (Finset.univ \ S)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, t i ≤ bundleVal (v i) (A i) := by
  let Y := (Finset.univ \ S) \ X
  rcases disjoint_cover_of_subset_compl hX with ⟨hSX, hSY, hXY, hU⟩
  have hsum_cho : bundleVal (v (π 2)) X + bundleVal (v (π 2)) Y =
      bundleVal (v (π 2)) (Finset.univ \ S) := by
    rw [← bundleVal_union_disjoint (v (π 2)) hXY, Finset.union_sdiff_of_subset hX]
  by_cases hY : t (π 2) ≤ bundleVal (v (π 2)) Y
  · refine ⟨tripleRolePartition π S X Y,
      isPartition_tripleRolePartition π hSX hSY hXY hU, fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutX
    · simpa using hY
  · have hX_cho : t (π 2) ≤ bundleVal (v (π 2)) X := by linarith
    have hU' : S ∪ Y ∪ X = Finset.univ := by
      rw [Finset.union_assoc, Finset.union_comm Y X, ← Finset.union_assoc, hU]
    refine ⟨tripleRolePartition π S Y X,
      isPartition_tripleRolePartition π hSY hSX hXY.symm hU', fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutY
    · simpa using hX_cho

/-- **Asymmetric 3-to-2 Lone-Bundle Allocation Theorem (Chores)**:
Dual of `exists_three_agent_of_bundle_goods` with upper-bound thresholds `t i`. -/
theorem exists_three_agent_of_bundle_chores {M : Type*} [Fintype M] [DecidableEq M]
    (c : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {S X : Finset M} (hX : X ⊆ Finset.univ \ S)
    (hrec : bundleVal (c (π 0)) S ≤ t (π 0))
    (hcutX : bundleVal (c (π 1)) X ≤ t (π 1))
    (hcutY : bundleVal (c (π 1)) ((Finset.univ \ S) \ X) ≤ t (π 1))
    (hcho : bundleVal (c (π 2)) (Finset.univ \ S) ≤ 2 * t (π 2)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, bundleVal (c i) (A i) ≤ t i := by
  let Y := (Finset.univ \ S) \ X
  rcases disjoint_cover_of_subset_compl hX with ⟨hSX, hSY, hXY, hU⟩
  have hsum_cho : bundleVal (c (π 2)) X + bundleVal (c (π 2)) Y =
      bundleVal (c (π 2)) (Finset.univ \ S) := by
    rw [← bundleVal_union_disjoint (c (π 2)) hXY, Finset.union_sdiff_of_subset hX]
  by_cases hY : bundleVal (c (π 2)) Y ≤ t (π 2)
  · refine ⟨tripleRolePartition π S X Y,
      isPartition_tripleRolePartition π hSX hSY hXY hU, fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutX
    · simpa using hY
  · have hX_cho : bundleVal (c (π 2)) X ≤ t (π 2) := by linarith
    have hU' : S ∪ Y ∪ X = Finset.univ := by
      rw [Finset.union_assoc, Finset.union_comm Y X, ← Finset.union_assoc, hU]
    refine ⟨tripleRolePartition π S Y X,
      isPartition_tripleRolePartition π hSY hSX hXY.symm hU', fun i => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
    fin_cases k
    · simpa using hrec
    · simpa using hcutY
    · simpa using hX_cho

/-- **Non-Unanimous Divider Theorem (Goods)**:
If divider `π 0` has a 3-partition `P` with all three bundles `≥ t (π 0)`, and agents `π 1`, `π 2`
find two *distinct* bundles `P a` and `P b` (`a ≠ b`) worth `≥ t (π 1)` and `≥ t (π 2)`
respectively, then assigning the third bundle `P (-(a + b))` to `π 0`, `P a` to `π 1`, and `P b`
to `π 2` satisfies all three agents. -/
theorem exists_three_agent_of_distinct_bundles_goods {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {P : Fin 3 → Finset M} (hP : IsPartition 3 P)
    (hd : ∀ k : Fin 3, t (π 0) ≤ bundleVal (v (π 0)) (P k))
    {a b : Fin 3} (hab : a ≠ b)
    (ha : t (π 1) ≤ bundleVal (v (π 1)) (P a))
    (hb : t (π 2) ≤ bundleVal (v (π 2)) (P b)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, t i ≤ bundleVal (v i) (A i) := by
  let c : Fin 3 := -(a + b)
  have hca : c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hU : P c ∪ P a ∪ P b = Finset.univ := by
    rw [← hP.2]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((he | he) | he)
      · exact ⟨c, he⟩
      · exact ⟨a, he⟩
      · exact ⟨b, he⟩
    · rintro ⟨k, hk⟩
      have hcov : k = c ∨ k = a ∨ k = b := by
        dsimp only [c]
        fin_cases a <;> fin_cases b <;> fin_cases k <;>
          first | exact absurd rfl hab | decide
      rcases hcov with rfl | rfl | rfl
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  refine ⟨tripleRolePartition π (P c) (P a) (P b),
    isPartition_tripleRolePartition π (hP.1 c a hca.1) (hP.1 c b hca.2) (hP.1 a b hab) hU,
    fun i => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
  fin_cases k
  · simpa using hd c
  · simpa using ha
  · simpa using hb

/-- **Non-Unanimous Divider Theorem (Chores)**:
Dual of `exists_three_agent_of_distinct_bundles_goods`. -/
theorem exists_three_agent_of_distinct_bundles_chores {M : Type*} [Fintype M] [DecidableEq M]
    (c_cost : Fin 3 → M → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3))
    {P : Fin 3 → Finset M} (hP : IsPartition 3 P)
    (hd : ∀ k : Fin 3, bundleVal (c_cost (π 0)) (P k) ≤ t (π 0))
    {a b : Fin 3} (hab : a ≠ b)
    (ha : bundleVal (c_cost (π 1)) (P a) ≤ t (π 1))
    (hb : bundleVal (c_cost (π 2)) (P b) ≤ t (π 2)) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧ ∀ i : Fin 3, bundleVal (c_cost i) (A i) ≤ t i := by
  let c : Fin 3 := -(a + b)
  have hca : c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hU : P c ∪ P a ∪ P b = Finset.univ := by
    rw [← hP.2]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((he | he) | he)
      · exact ⟨c, he⟩
      · exact ⟨a, he⟩
      · exact ⟨b, he⟩
    · rintro ⟨k, hk⟩
      have hcov : k = c ∨ k = a ∨ k = b := by
        dsimp only [c]
        fin_cases a <;> fin_cases b <;> fin_cases k <;>
          first | exact absurd rfl hab | decide
      rcases hcov with rfl | rfl | rfl
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  refine ⟨tripleRolePartition π (P c) (P a) (P b),
    isPartition_tripleRolePartition π (hP.1 c a hca.1) (hP.1 c b hca.2) (hP.1 a b hab) hU,
    fun i => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, π k = i := ⟨π.symm i, π.apply_symm_apply i⟩
  fin_cases k
  · simpa using hd c
  · simpa using ha
  · simpa using hb

end ThreeAgentAsymmetricReduction

section OrderedValidReductions

/-- **Valid Reduction R1 (`|S| = 1`)**:
Removing any single item `e` from a 3-partition `P` whose bundles all have nonnegative value `≥ μ`
leaves two disjoint bundles `X, Y` partitioning `Finset.univ \ {e}` both of value `≥ μ`. -/
lemma twoWaySplit_compl_singleton {M : Type*} [Fintype M] [DecidableEq M]
    {w : M → ℝ} (hw : ∀ x, 0 ≤ w x) {μ : ℝ}
    {P : Fin 3 → Finset M} (hP : IsPartition 3 P) (hμ : ∀ k : Fin 3, μ ≤ bundleVal w (P k))
    (e : M) :
    ∃ X ⊆ Finset.univ \ ({e} : Finset M),
      μ ≤ bundleVal w X ∧ μ ≤ bundleVal w ((Finset.univ \ ({e} : Finset M)) \ X) := by
  rcases hP.exists_mem e with ⟨k₀, hk₀⟩
  let k₁ : Fin 3 := k₀ + 1
  let k₂ : Fin 3 := k₀ + 2
  have hk₁₀ : k₁ ≠ k₀ := by fin_cases k₀ <;> decide
  have hk₂₀ : k₂ ≠ k₀ := by fin_cases k₀ <;> decide
  have hk₂₁ : k₂ ≠ k₁ := by fin_cases k₀ <;> decide
  have hX_sub : P k₁ ⊆ Finset.univ \ ({e} : Finset M) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl
    exact Finset.disjoint_left.mp (hP.1 k₁ k₀ hk₁₀) hx hk₀
  have hY_sub : P k₂ ⊆ (Finset.univ \ ({e} : Finset M)) \ P k₁ := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    refine ⟨?_, fun hx1 => Finset.disjoint_left.mp (hP.1 k₂ k₁ hk₂₁) hx hx1⟩
    rintro rfl
    exact Finset.disjoint_left.mp (hP.1 k₂ k₀ hk₂₀) hx hk₀
  exact ⟨P k₁, hX_sub, hμ k₁, le_trans (hμ k₂) (bundleVal_mono hw hY_sub)⟩

/-- **Valid Ordered Reduction R2 (`S = {2, 3}` on `Fin m`, `4 ≤ m`)**:
For any nonnegative antitone valuation `w : Fin m → ℝ` (`4 ≤ m`) and any 3-partition `P` with all
bundles of value `≥ μ`, removing `{⟨2, _⟩, ⟨3, _⟩}` admits a 2-way split of the remaining items
in which *both* halves still have value `≥ μ`. -/
lemma twoWaySplit_compl_pair_two_three {m : ℕ} (hm : 4 ≤ m)
    {w : Fin m → ℝ} (hw : ∀ x, 0 ≤ w x) (hant : Antitone w) {μ : ℝ}
    {P : Fin 3 → Finset (Fin m)} (hP : IsPartition 3 P)
    (hμ : ∀ k : Fin 3, μ ≤ bundleVal w (P k)) :
    let e₂ : Fin m := ⟨2, by omega⟩
    let e₃ : Fin m := ⟨3, by omega⟩
    ∃ X ⊆ Finset.univ \ ({e₂, e₃} : Finset (Fin m)),
      μ ≤ bundleVal w X ∧ μ ≤ bundleVal w ((Finset.univ \ ({e₂, e₃} : Finset (Fin m))) \ X) := by
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  let e₂ : Fin m := ⟨2, by omega⟩
  let e₃ : Fin m := ⟨3, by omega⟩
  have h02 : e₀ ≠ e₂ := by simp [e₀, e₂]
  have h03 : e₀ ≠ e₃ := by simp [e₀, e₃]
  have h12 : e₁ ≠ e₂ := by simp [e₁, e₂]
  have h13 : e₁ ≠ e₃ := by simp [e₁, e₃]
  have h01 : e₀ ≠ e₁ := by simp [e₀, e₁]
  have hw02 : w e₂ ≤ w e₀ := hant (by simp [e₀, e₂, Fin.le_iff_val_le_val])
  have hw12 : w e₂ ≤ w e₁ := hant (by simp [e₁, e₂, Fin.le_iff_val_le_val])
  have hw03 : w e₃ ≤ w e₀ := hant (by simp [e₀, e₃, Fin.le_iff_val_le_val])
  have hw13 : w e₃ ≤ w e₁ := hant (by simp [e₁, e₃, Fin.le_iff_val_le_val])
  rcases hP.exists_mem e₂ with ⟨a, ha⟩
  rcases hP.exists_mem e₃ with ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab
    let k₁ : Fin 3 := a + 1
    let k₂ : Fin 3 := a + 2
    have hk₁a : k₁ ≠ a := by fin_cases a <;> decide
    have hk₂a : k₂ ≠ a := by fin_cases a <;> decide
    have hk₂₁ : k₂ ≠ k₁ := by fin_cases a <;> decide
    have hX : P k₁ ⊆ Finset.univ \ ({e₂, e₃} : Finset (Fin m)) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp (hP.1 k₁ a hk₁a) hx (h ▸ ha),
             fun h => Finset.disjoint_left.mp (hP.1 k₁ a hk₁a) hx (h ▸ hb)⟩
    have hY : P k₂ ⊆ (Finset.univ \ ({e₂, e₃} : Finset (Fin m))) \ P k₁ := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨⟨fun h => Finset.disjoint_left.mp (hP.1 k₂ a hk₂a) hx (h ▸ ha),
              fun h => Finset.disjoint_left.mp (hP.1 k₂ a hk₂a) hx (h ▸ hb)⟩,
             fun hx1 => Finset.disjoint_left.mp (hP.1 k₂ k₁ hk₂₁) hx hx1⟩
    exact ⟨P k₁, hX, hμ k₁, le_trans (hμ k₂) (bundleVal_mono hw hY)⟩
  · let c : Fin 3 := -(a + b)
    have hca : c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    by_cases hboth : e₀ ∈ P c ∧ e₁ ∈ P c
    · -- Both `e₀` and `e₁` belong to `P c`: pair `P a \ {e₂}` with `e₀` and `P b \ {e₃}` with `e₁`!
      let X : Finset (Fin m) := (P a \ {e₂}) ∪ {e₀}
      have he₀_not_Pa : e₀ ∉ P a :=
        fun h => Finset.disjoint_left.mp (hP.1 c a hca.1) hboth.1 h
      have he₁_not_Pb : e₁ ∉ P b :=
        fun h => Finset.disjoint_left.mp (hP.1 c b hca.2) hboth.2 h
      have he₁_not_Pa : e₁ ∉ P a :=
        fun h => Finset.disjoint_left.mp (hP.1 c a hca.1) hboth.2 h
      have hX_sub : X ⊆ Finset.univ \ ({e₂, e₃} : Finset (Fin m)) := by
        intro x hx
        simp only [X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ,
          Finset.mem_insert, true_and, not_or] at hx ⊢
        rcases hx with ⟨hxa, hne2⟩ | rfl
        · exact ⟨hne2, fun h => Finset.disjoint_left.mp (hP.1 a b hab) hxa (h ▸ hb)⟩
        · exact ⟨h02, h03⟩
      have hvalX : μ ≤ bundleVal w X := by
        have hdisjX : Disjoint (P a \ {e₂}) {e₀} :=
          Finset.disjoint_singleton_right.mpr fun h => he₀_not_Pa (Finset.sdiff_subset h)
        rw [bundleVal_union_disjoint w hdisjX, bundleVal_sdiff w (Finset.singleton_subset_iff.mpr ha),
          bundleVal_singleton, bundleVal_singleton]
        linarith [hμ a]
      let Y₀ : Finset (Fin m) := (P b \ {e₃}) ∪ {e₁}
      have hY₀_sub : Y₀ ⊆ (Finset.univ \ ({e₂, e₃} : Finset (Fin m))) \ X := by
        intro x hx
        simp only [Y₀, X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hx ⊢
        rcases hx with ⟨hxb, hne3⟩ | rfl
        · refine ⟨⟨fun h => Finset.disjoint_left.mp (hP.1 b a (Ne.symm hab)) hxb (h ▸ ha), hne3⟩,
            fun hxa => Finset.disjoint_left.mp (hP.1 b a (Ne.symm hab)) hxb hxa.1,
            fun h0 => Finset.disjoint_left.mp (hP.1 c b hca.2) hboth.1 (h0 ▸ hxb)⟩
        · exact ⟨⟨h12, h13⟩, fun hxa => he₁_not_Pa hxa.1, h01.symm⟩
      have hvalY₀ : μ ≤ bundleVal w Y₀ := by
        have hdisjY : Disjoint (P b \ {e₃}) {e₁} :=
          Finset.disjoint_singleton_right.mpr fun h => he₁_not_Pb (Finset.sdiff_subset h)
        rw [bundleVal_union_disjoint w hdisjY, bundleVal_sdiff w (Finset.singleton_subset_iff.mpr hb),
          bundleVal_singleton, bundleVal_singleton]
        linarith [hμ b]
      exact ⟨X, hX_sub, hvalX, le_trans hvalY₀ (bundleVal_mono hw hY₀_sub)⟩
    · -- At least one of `e₀, e₁` is not in `P c`, hence lies in `P a` or `P b`: take `X := P c`!
      have hPc_sub : P c ⊆ Finset.univ \ ({e₂, e₃} : Finset (Fin m)) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or]
        exact ⟨fun h => Finset.disjoint_left.mp (hP.1 c a hca.1) hx (h ▸ ha),
               fun h => Finset.disjoint_left.mp (hP.1 c b hca.2) hx (h ▸ hb)⟩
      have hex : ∃ e_star : Fin m, (e_star = e₀ ∨ e_star = e₁) ∧ e_star ∉ P c := by
        by_cases h0c : e₀ ∈ P c
        · exact ⟨e₁, Or.inr rfl, fun h1c => hboth ⟨h0c, h1c⟩⟩
        · exact ⟨e₀, Or.inl rfl, h0c⟩
      rcases hex with ⟨e_star, he_id, he_not_c⟩
      have hw_star2 : w e₂ ≤ w e_star := by rcases he_id with rfl | rfl <;> assumption
      have hw_star3 : w e₃ ≤ w e_star := by rcases he_id with rfl | rfl <;> assumption
      have he_ne2 : e_star ≠ e₂ := by rcases he_id with rfl | rfl <;> assumption
      have he_ne3 : e_star ≠ e₃ := by rcases he_id with rfl | rfl <;> assumption
      rcases hP.exists_mem e_star with ⟨k_star, hk_star⟩
      have hcov : k_star = c ∨ k_star = a ∨ k_star = b := by
        dsimp only [c]
        fin_cases a <;> fin_cases b <;> fin_cases k_star <;>
          first | exact absurd rfl hab | decide
      rcases hcov with hkc | hka | hkb
      · rw [hkc] at hk_star
        exact absurd hk_star he_not_c
      · -- `e_star ∈ P a`: `(P b \ {e₃}) ∪ {e_star}` lies in `(Finset.univ \ {e₂, e₃}) \ P c`!
        rw [hka] at hk_star
        let Y₀ : Finset (Fin m) := (P b \ {e₃}) ∪ {e_star}
        have hY₀_sub : Y₀ ⊆ (Finset.univ \ ({e₂, e₃} : Finset (Fin m))) \ P c := by
          intro x hx
          simp only [Y₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hx ⊢
          rcases hx with ⟨hxb, hne3⟩ | rfl
          · exact ⟨⟨fun h => Finset.disjoint_left.mp (hP.1 b a (Ne.symm hab)) hxb (h ▸ ha), hne3⟩,
              fun hxc => Finset.disjoint_left.mp (hP.1 b c hca.2.symm) hxb hxc⟩
          · exact ⟨⟨he_ne2, he_ne3⟩, he_not_c⟩
        have hdisjY : Disjoint (P b \ {e₃}) {e_star} :=
          Finset.disjoint_singleton_right.mpr fun h =>
            Finset.disjoint_left.mp (hP.1 b a (Ne.symm hab)) (Finset.sdiff_subset h) hk_star
        have hvalY₀ : μ ≤ bundleVal w Y₀ := by
          rw [bundleVal_union_disjoint w hdisjY,
            bundleVal_sdiff w (Finset.singleton_subset_iff.mpr hb),
            bundleVal_singleton, bundleVal_singleton]
          linarith [hμ b]
        exact ⟨P c, hPc_sub, hμ c, le_trans hvalY₀ (bundleVal_mono hw hY₀_sub)⟩
      · -- `e_star ∈ P b`: `(P a \ {e₂}) ∪ {e_star}` lies in `(Finset.univ \ {e₂, e₃}) \ P c`!
        rw [hkb] at hk_star
        let Y₀ : Finset (Fin m) := (P a \ {e₂}) ∪ {e_star}
        have hY₀_sub : Y₀ ⊆ (Finset.univ \ ({e₂, e₃} : Finset (Fin m))) \ P c := by
          intro x hx
          simp only [Y₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hx ⊢
          rcases hx with ⟨hxa, hne2⟩ | rfl
          · exact ⟨⟨hne2, fun h => Finset.disjoint_left.mp (hP.1 a b hab) hxa (h ▸ hb)⟩,
              fun hxc => Finset.disjoint_left.mp (hP.1 a c hca.1.symm) hxa hxc⟩
          · exact ⟨⟨he_ne2, he_ne3⟩, he_not_c⟩
        have hdisjY : Disjoint (P a \ {e₂}) {e_star} :=
          Finset.disjoint_singleton_right.mpr fun h =>
            Finset.disjoint_left.mp (hP.1 a b hab) (Finset.sdiff_subset h) hk_star
        have hvalY₀ : μ ≤ bundleVal w Y₀ := by
          rw [bundleVal_union_disjoint w hdisjY,
            bundleVal_sdiff w (Finset.singleton_subset_iff.mpr ha),
            bundleVal_singleton, bundleVal_singleton]
          linarith [hμ a]
        exact ⟨P c, hPc_sub, hμ c, le_trans hvalY₀ (bundleVal_mono hw hY₀_sub)⟩

/-- **Ordered 3-Agent Goods Reduction R1**:
On any nonnegative 3-agent goods instance (`α ≤ 1`), if some agent `i` values a single item `e` at
`≥ α * maximinShare 3 (v i)`, then an `α`-MMS allocation exists immediately. -/
theorem alphaMMSGoods_of_singleton {M : Type*} [Fintype M] [DecidableEq M]
    {α : ℝ} (hα : α ≤ 1) (v : Fin 3 → M → ℝ) (hv : ∀ i x, 0 ≤ v i x)
    {i₀ : Fin 3} {e : M} (he : α * maximinShare 3 (v i₀) ≤ v i₀ e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have h3 : 0 < 3 := by decide
  rcases exists_isPartition_maximinShare h3 (v (π 1)) with ⟨P₁, hP₁, _, hP₁_val⟩
  rcases twoWaySplit_compl_singleton (hv (π 1)) hP₁ hP₁_val e with ⟨X, hX, hX₁, hY₁⟩
  rcases exists_isPartition_maximinShare h3 (v (π 2)) with ⟨P₂, hP₂, _, hP₂_val⟩
  rcases twoWaySplit_compl_singleton (hv (π 2)) hP₂ hP₂_val e with ⟨Z, hZ, hZ₂, hW₂⟩
  have hcho_sum : 2 * maximinShare 3 (v (π 2)) ≤
      bundleVal (v (π 2)) (Finset.univ \ ({e} : Finset M)) := by
    rcases disjoint_cover_of_subset_compl hZ with ⟨_, _, hZW, _⟩
    have h1 : bundleVal (v (π 2)) Z + bundleVal (v (π 2)) ((Finset.univ \ {e}) \ Z) =
        bundleVal (v (π 2)) (Finset.univ \ {e}) := by
      rw [← bundleVal_union_disjoint (v (π 2)) hZW, Finset.union_sdiff_of_subset hZ]
    linarith
  have hmms_cut_nn : 0 ≤ maximinShare 3 (v (π 1)) := maximinShare_nonneg 3 (hv (π 1))
  have hmms_cho_nn : 0 ≤ maximinShare 3 (v (π 2)) := maximinShare_nonneg 3 (hv (π 2))
  have hcut_α : α * maximinShare 3 (v (π 1)) ≤ maximinShare 3 (v (π 1)) := by
    nlinarith
  have hcho_α : 2 * (α * maximinShare 3 (v (π 2))) ≤ 2 * maximinShare 3 (v (π 2)) := by
    nlinarith
  rcases exists_three_agent_of_bundle_goods v (fun i => α * maximinShare 3 (v i)) π hX
    (by simpa [π] using he)
    (le_trans hcut_α hX₁) (le_trans hcut_α hY₁) (le_trans hcho_α hcho_sum) with
    ⟨A, hA_part, hA_val⟩
  exact ⟨A, hA_part, hA_val⟩

/-- **Ordered 3-Agent Goods Reduction R2 (`{2, 3}`)**:
On an ordered 3-agent goods instance (`4 ≤ m`, `α ≤ 1`), if some agent `i₀` satisfies
`α * maximinShare 3 (v i₀) ≤ v i₀ 2 + v i₀ 3`, then an `α`-MMS allocation exists immediately. -/
theorem alphaMMSGoods_of_pair_two_three {m : ℕ} (hm : 4 ≤ m)
    {α : ℝ} (hα : α ≤ 1) (v : Fin 3 → Fin m → ℝ) (hOrd : IsOrderedInstance v)
    {i₀ : Fin 3}
    (hpair : α * maximinShare 3 (v i₀) ≤ v i₀ ⟨2, by omega⟩ + v i₀ ⟨3, by omega⟩) :
    ∃ A : Fin 3 → Finset (Fin m), IsAlphaMMSGoods α v A := by
  let e₂ : Fin m := ⟨2, by omega⟩
  let e₃ : Fin m := ⟨3, by omega⟩
  have h23 : e₂ ≠ e₃ := by simp [e₂, e₃]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have h3 : 0 < 3 := by decide
  rcases exists_isPartition_maximinShare h3 (v (π 1)) with ⟨P₁, hP₁, _, hP₁_val⟩
  rcases twoWaySplit_compl_pair_two_three hm (hOrd.1 (π 1)) (hOrd.2 (π 1)) hP₁ hP₁_val with
    ⟨X, hX, hX₁, hY₁⟩
  rcases exists_isPartition_maximinShare h3 (v (π 2)) with ⟨P₂, hP₂, _, hP₂_val⟩
  rcases twoWaySplit_compl_pair_two_three hm (hOrd.1 (π 2)) (hOrd.2 (π 2)) hP₂ hP₂_val with
    ⟨Z, hZ, hZ₂, hW₂⟩
  have hcho_sum : 2 * maximinShare 3 (v (π 2)) ≤
      bundleVal (v (π 2)) (Finset.univ \ ({e₂, e₃} : Finset (Fin m))) := by
    rcases disjoint_cover_of_subset_compl hZ with ⟨_, _, hZW, _⟩
    have h1 : bundleVal (v (π 2)) Z + bundleVal (v (π 2)) ((Finset.univ \ {e₂, e₃}) \ Z) =
        bundleVal (v (π 2)) (Finset.univ \ {e₂, e₃}) := by
      rw [← bundleVal_union_disjoint (v (π 2)) hZW, Finset.union_sdiff_of_subset hZ]
    linarith
  have hmms_cut_nn : 0 ≤ maximinShare 3 (v (π 1)) := maximinShare_nonneg 3 (hOrd.1 (π 1))
  have hmms_cho_nn : 0 ≤ maximinShare 3 (v (π 2)) := maximinShare_nonneg 3 (hOrd.1 (π 2))
  have hrec : α * maximinShare 3 (v (π 0)) ≤ bundleVal (v (π 0)) ({e₂, e₃} : Finset (Fin m)) := by
    have hb : bundleVal (v i₀) ({e₂, e₃} : Finset (Fin m)) = v i₀ e₂ + v i₀ e₃ := by
      simp [bundleVal, Finset.sum_pair h23]
    simpa [π, hb] using hpair
  rcases exists_three_agent_of_bundle_goods v (fun i => α * maximinShare 3 (v i)) π hX hrec
    (le_trans (by nlinarith [hα, hmms_cut_nn]) hX₁)
    (le_trans (by nlinarith [hα, hmms_cut_nn]) hY₁)
    (le_trans (by nlinarith [hα, hmms_cho_nn]) hcho_sum) with ⟨A, hA_part, hA_val⟩
  exact ⟨A, hA_part, hA_val⟩

end OrderedValidReductions

end TruthMines.ThreeAgentMMS
