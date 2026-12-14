/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ThreeAgentMMS.CutAndChoose

/-!
# Lossless 27-Atom (`3 × 3 × 3`) Tensor Compression and Compact Unit-Slice Polytope Reduction

For three agents with nonnegative additive valuations (or costs) over an arbitrary finite item set
`M`, intersecting optimal 3-partitions `P₀, P₁, P₂ : Fin 3 → Finset M` of the three agents
partitions `M` into `3³ = 27` pairwise disjoint atomic cells

`atomCell P₀ P₁ P₂ (r, c, l) = P₀ r ∩ P₁ c ∩ P₂ l`

indexed by `Atom27 := Fin 3 × Fin 3 × Fin 3`.

This module proves:
1. **Lossless 27-Atom Compression (`exists_alphaMMSGoods_of_atom27`,
   `exists_betaMMSChores_of_atom27`)**: any `α`-MMS (resp. `β`-MMS) allocation on the compressed
   27-item instance lifts via `expandAtom27Partition` to an `α`-MMS (resp. `β`-MMS) allocation on
   `M` with identical bundle values for all three agents.
2. **Exact Unit-Slice Normalization (`IsUnitSliceTensor27`,
   `exists_alphaMMSGoods_of_unitSliceTensor27`, `exists_betaMMSChores_of_unitSliceTensor27`)**:
   by positive scaling and monotone slice adjustment (scaling excess slice sums down for goods, and
   distributing slack uniformly across the 9 cells of each slice for chores), universal existence
   of `α`-MMS goods allocations (`0 ≤ α ≤ 1`) and `β`-MMS chores allocations (`1 ≤ β`) across *all*
   finite item sets `M` reduces without loss of generality to the compact 81-variable polytope
   `IsUnitSliceTensor27 w` (`w : Fin 3 → Atom27 → [0, 1]` with every coordinate slice of every
   agent summing to `1`), and further to `IsUnanimousBadSliceTensor27` where for each agent `d`,
   both non-zero slices `1` and `2` are unacceptable to *both* other agents.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ThreeAgentMMS

/-- Index type `Fin 3 × Fin 3 × Fin 3` of the `3³ = 27` atomic intersections of three 3-partitions. -/
abbrev Atom27 : Type := Fin 3 × Fin 3 × Fin 3

/-- Agent `i`'s coordinate projection `(r, c, l) ↦ r` (`i = 0`), `c` (`i = 1`), or `l` (`i = 2`). -/
def atomCoord (i : Fin 3) (idx : Atom27) : Fin 3 :=
  match i with
  | 0 => idx.1
  | 1 => idx.2.1
  | 2 => idx.2.2

/-- The `k`-th coordinate slice `{idx : Atom27 | atomCoord i idx = k}` of `Atom27` for agent `i`. -/
def atomSlice (i : Fin 3) (k : Fin 3) : Finset Atom27 :=
  Finset.univ.filter (fun idx => atomCoord i idx = k)

lemma mem_atomSlice {i k : Fin 3} {idx : Atom27} :
    idx ∈ atomSlice i k ↔ atomCoord i idx = k := by
  simp [atomSlice]

lemma isPartition_atomSlice (i : Fin 3) : IsPartition 3 (atomSlice i) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro idx ha hb
    rw [mem_atomSlice] at ha hb
    exact hab (ha.symm.trans hb)
  · ext idx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_atomSlice]
    exact ⟨atomCoord i idx, rfl⟩

lemma card_atomSlice (i k : Fin 3) : (atomSlice i k).card = 9 := by
  fin_cases i <;> fin_cases k <;> decide

section Compression

/-- The `(r, c, l)` atomic cell `P 0 r ∩ P 1 c ∩ P 2 l` determined by three 3-partitions. -/
def atomCell {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M) (idx : Atom27) :
    Finset M :=
  P 0 idx.1 ∩ P 1 idx.2.1 ∩ P 2 idx.2.2

lemma mem_atomCell {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (idx : Atom27) (e : M) :
    e ∈ atomCell P idx ↔ e ∈ P 0 idx.1 ∧ e ∈ P 1 idx.2.1 ∧ e ∈ P 2 idx.2.2 := by
  simp [atomCell]

lemma disjoint_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    {idx₁ idx₂ : Atom27} (hne : idx₁ ≠ idx₂) :
    Disjoint (atomCell P idx₁) (atomCell P idx₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_atomCell] at h1 h2
  apply hne
  rcases idx₁ with ⟨r₁, c₁, l₁⟩
  rcases idx₂ with ⟨r₂, c₂, l₂⟩
  have hr : r₁ = r₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 0).1 r₁ r₂ h) h1.1 h2.1
  have hc : c₁ = c₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 1).1 c₁ c₂ h) h1.2.1 h2.2.1
  have hl : l₁ = l₂ := by
    by_contra h
    exact Finset.disjoint_left.mp ((hP 2).1 l₁ l₂ h) h1.2.2 h2.2.2
  simp [hr, hc, hl]

lemma biUnion_atomSlice_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (i k : Fin 3) :
    (atomSlice i k).biUnion (atomCell P) = P i k := by
  ext e
  simp only [Finset.mem_biUnion, mem_atomSlice, mem_atomCell]
  rcases (hP 0).exists_mem e with ⟨r₀, hr₀⟩
  rcases (hP 1).exists_mem e with ⟨c₀, hc₀⟩
  rcases (hP 2).exists_mem e with ⟨l₀, hl₀⟩
  fin_cases i
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, he, _, _⟩
      exact he
    · intro he
      exact ⟨(k, c₀, l₀), rfl, he, hc₀, hl₀⟩
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, _, he, _⟩
      exact he
    · intro he
      exact ⟨(r₀, k, l₀), rfl, hr₀, he, hl₀⟩
  · constructor
    · rintro ⟨⟨r, c, l⟩, rfl, _, _, he⟩
      exact he
    · intro he
      exact ⟨(r₀, c₀, k), rfl, hr₀, hc₀, he⟩

lemma biUnion_univ_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i)) :
    (Finset.univ : Finset Atom27).biUnion (atomCell P) = Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_atomCell]
  rcases (hP 0).exists_mem e with ⟨r, hr⟩
  rcases (hP 1).exists_mem e with ⟨c, hc⟩
  rcases (hP 2).exists_mem e with ⟨l, hl⟩
  exact ⟨(r, c, l), hr, hc, hl⟩

/-- Compressed 27-atom weight function `idx ↦ bundleVal (v i) (atomCell P idx)`. -/
def compressWeights27 {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (v : Fin 3 → M → ℝ) : Fin 3 → Atom27 → ℝ :=
  fun i idx => bundleVal (v i) (atomCell P idx)

/-- Lift a 3-partition `Q : Fin 3 → Finset Atom27` back to a 3-partition of `M`. -/
def expandAtom27Partition {M : Type*} [DecidableEq M] (P : Fin 3 → Fin 3 → Finset M)
    (Q : Fin 3 → Finset Atom27) : Fin 3 → Finset M :=
  fun i => (Q i).biUnion (atomCell P)

lemma bundleVal_biUnion_atomCell {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (w : M → ℝ) (S : Finset Atom27) :
    bundleVal w (S.biUnion (atomCell P)) = ∑ idx ∈ S, bundleVal w (atomCell P idx) := by
  have hdisj : (↑S : Set Atom27).PairwiseDisjoint (atomCell P) :=
    fun a _ b _ hab => disjoint_atomCell hP hab
  simpa [bundleVal] using Finset.sum_biUnion hdisj

lemma bundleVal_compressWeights27_atomSlice {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    (v : Fin 3 → M → ℝ) (i k : Fin 3) :
    bundleVal (compressWeights27 P v i) (atomSlice i k) = bundleVal (v i) (P i k) := by
  have h1 : bundleVal (compressWeights27 P v i) (atomSlice i k) =
      ∑ idx ∈ atomSlice i k, bundleVal (v i) (atomCell P idx) := rfl
  rw [h1, ← bundleVal_biUnion_atomCell hP (v i) (atomSlice i k),
    biUnion_atomSlice_atomCell hP i k]

lemma isPartition_expandAtom27Partition {M : Type*} [Fintype M] [DecidableEq M]
    {P : Fin 3 → Fin 3 → Finset M} (hP : ∀ i : Fin 3, IsPartition 3 (P i))
    {Q : Fin 3 → Finset Atom27} (hQ : IsPartition 3 Q) :
    IsPartition 3 (expandAtom27Partition P Q) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e hei hej
    simp only [expandAtom27Partition, Finset.mem_biUnion] at hei hej
    rcases hei with ⟨idx₁, h1mem, he1⟩
    rcases hej with ⟨idx₂, h2mem, he2⟩
    by_cases hidx : idx₁ = idx₂
    · subst hidx
      exact Finset.disjoint_left.mp (hQ.1 i j hij) h1mem h2mem
    · exact Finset.disjoint_left.mp (disjoint_atomCell hP hidx) he1 he2
  · ext e
    simp only [expandAtom27Partition, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have he : e ∈ (Finset.univ : Finset Atom27).biUnion (atomCell P) := by
      rw [biUnion_univ_atomCell hP]; exact Finset.mem_univ e
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨idx, _, he_idx⟩
    rcases hQ.exists_mem idx with ⟨i, hi⟩
    exact ⟨i, idx, hi, he_idx⟩

end Compression

section CompactPolytopeReduction

/-- A 3-agent 27-atom tensor `w : Fin 3 → Atom27 → ℝ` lies in the **unit-slice polytope**
`Δ₂₇³ ⊂ [0, 1]⁸¹` if all weights are nonnegative and each agent's three coordinate slices sum to
`1` (so every agent has `maximinShare = proportionalShare = minimaxShare = 1`). -/
def IsUnitSliceTensor27 (w : Fin 3 → Atom27 → ℝ) : Prop :=
  (∀ (i : Fin 3) (idx : Atom27), 0 ≤ w i idx) ∧
  (∀ (i k : Fin 3), bundleVal (w i) (atomSlice i k) = 1)

lemma IsUnitSliceTensor27.entry_le_one {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) (idx : Atom27) : w i idx ≤ 1 := by
  have hmem : idx ∈ atomSlice i (atomCoord i idx) := mem_atomSlice.mpr rfl
  have hle : bundleVal (w i) {idx} ≤ bundleVal (w i) (atomSlice i (atomCoord i idx)) :=
    bundleVal_mono (hw.1 i) (Finset.singleton_subset_iff.mpr hmem)
  simpa [hw.2 i (atomCoord i idx)] using hle

lemma IsUnitSliceTensor27.sum_univ_eq_three {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) : ∑ idx : Atom27, w i idx = 3 := by
  rw [← sum_bundleVal_of_isPartition (isPartition_atomSlice i) (w i)]
  simp [hw.2 i]

lemma IsUnitSliceTensor27.maximinShare_eq_one {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) : maximinShare 3 (w i) = 1 := by
  have h3 : 0 < 3 := by decide
  apply le_antisymm
  · have hps := maximinShare_le_proportionalShare h3 (w i)
    rw [proportionalShare, hw.sum_univ_eq_three i] at hps
    norm_num at hps ⊢
    exact hps
  · exact le_maximinShare_of_isPartition h3 (isPartition_atomSlice i) (fun k => (hw.2 i k).ge)

lemma IsUnitSliceTensor27.minimaxShare_eq_one {w : Fin 3 → Atom27 → ℝ} (hw : IsUnitSliceTensor27 w)
    (i : Fin 3) : minimaxShare 3 (w i) = 1 := by
  have h3 : 0 < 3 := by decide
  apply le_antisymm
  · exact minimaxShare_le_of_isPartition h3 (isPartition_atomSlice i) (fun k => (hw.2 i k).le)
  · have hps := proportionalShare_le_minimaxShare h3 (w i)
    rw [proportionalShare, hw.sum_univ_eq_three i] at hps
    norm_num at hps ⊢
    exact hps

/-- **Lossless Reduction of Arbitrary 3-Agent Additive Goods Instances to `IsUnitSliceTensor27`**:
If every `IsUnitSliceTensor27` instance on `Atom27` admits a 3-partition giving every agent bundle
value `≥ α`, then *every* nonnegative 3-agent additive goods instance over *any* finite item set `M`
admits an `α`-MMS allocation. -/
theorem exists_alphaMMSGoods_of_unitSliceTensor27 {α : ℝ}
    (hUnit : ∀ w : Fin 3 → Atom27 → ℝ, IsUnitSliceTensor27 w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i))
    {M : Type*} [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ)
    (hv : ∀ (i : Fin 3) (e : M), 0 ≤ v i e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  have h3 : 0 < 3 := by decide
  choose P hP_part _ hP_mms using fun i : Fin 3 => exists_isPartition_maximinShare h3 (v i)
  let raw : Fin 3 → Atom27 → ℝ := compressWeights27 P v
  have hraw_nn : ∀ i idx, 0 ≤ raw i idx := fun i idx => bundleVal_nonneg (hv i) _
  -- Normalize each slice `(i, k)`: if `maximinShare 3 (v i) > 0`, scale slice `k` by its slice sum
  -- `S i k ≥ maximinShare 3 (v i) > 0`; if `maximinShare 3 (v i) = 0`, place uniform `1 / 9`.
  let S : Fin 3 → Fin 3 → ℝ := fun i k => bundleVal (raw i) (atomSlice i k)
  have hS_eq : ∀ i k, S i k = bundleVal (v i) (P i k) :=
    fun i k => bundleVal_compressWeights27_atomSlice hP_part v i k
  have hS_ge : ∀ i k, maximinShare 3 (v i) ≤ S i k := by
    intro i k; rw [hS_eq]; exact hP_mms i k
  let w : Fin 3 → Atom27 → ℝ := fun i idx =>
    if 0 < maximinShare 3 (v i) then raw i idx / S i (atomCoord i idx) else 1 / 9
  have hw_unit : IsUnitSliceTensor27 w := by
    refine ⟨fun i idx => ?_, fun i k => ?_⟩
    · simp only [w]
      split_ifs with hpos
      · exact div_nonneg (hraw_nn i idx) (le_trans (le_of_lt hpos) (hS_ge i _))
      · norm_num
    · simp only [bundleVal, w]
      split_ifs with hpos
      · have hSik_pos : 0 < S i k := lt_of_lt_of_le hpos (hS_ge i k)
        have hcongr : ∑ idx ∈ atomSlice i k, raw i idx / S i (atomCoord i idx) =
            (∑ idx ∈ atomSlice i k, raw i idx) / S i k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          rw [mem_atomSlice.mp hidx]
        rw [hcongr]
        exact div_self (ne_of_gt hSik_pos)
      · simp [card_atomSlice]
  rcases hUnit w hw_unit with ⟨Q, hQ_part, hQ_val⟩
  refine ⟨expandAtom27Partition P Q, isPartition_expandAtom27Partition hP_part hQ_part, fun i => ?_⟩
  rw [expandAtom27Partition, bundleVal_biUnion_atomCell hP_part (v i) (Q i)]
  have hmms_nn : 0 ≤ maximinShare 3 (v i) := maximinShare_nonneg 3 (hv i)
  rcases eq_or_lt_of_le hmms_nn with hmms0 | hmms_pos
  · rw [← hmms0, mul_zero]
    exact Finset.sum_nonneg fun idx _ => hraw_nn i idx
  · calc
      α * maximinShare 3 (v i)
          ≤ bundleVal (w i) (Q i) * maximinShare 3 (v i) :=
            mul_le_mul_of_nonneg_right (hQ_val i) (le_of_lt hmms_pos)
      _ = ∑ idx ∈ Q i, (raw i idx / S i (atomCoord i idx)) * maximinShare 3 (v i) := by
            simp [bundleVal, w, hmms_pos, Finset.sum_mul]
      _ ≤ ∑ idx ∈ Q i, raw i idx := by
            refine Finset.sum_le_sum fun idx _ => ?_
            have hSik_ge : maximinShare 3 (v i) ≤ S i (atomCoord i idx) := hS_ge i _
            have hSik_pos : 0 < S i (atomCoord i idx) := lt_of_lt_of_le hmms_pos hSik_ge
            rw [div_mul_eq_mul_div, div_le_iff₀ hSik_pos]
            exact mul_le_mul_of_nonneg_left hSik_ge (hraw_nn i idx)

/-- **Lossless Reduction of Arbitrary 3-Agent Additive Chores Instances to `IsUnitSliceTensor27`**:
If every `IsUnitSliceTensor27` instance on `Atom27` admits a 3-partition giving every agent bundle
cost `≤ β`, then *every* nonnegative 3-agent additive chores instance over *any* finite chore set
`M` admits a `β`-MMS allocation. -/
theorem exists_betaMMSChores_of_unitSliceTensor27 {β : ℝ}
    (hUnit : ∀ w : Fin 3 → Atom27 → ℝ, IsUnitSliceTensor27 w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, bundleVal (w i) (Q i) ≤ β)
    {M : Type*} [Fintype M] [DecidableEq M] (c : Fin 3 → M → ℝ)
    (hc : ∀ (i : Fin 3) (e : M), 0 ≤ c i e) :
    ∃ A : Fin 3 → Finset M, IsBetaMMSChores β c A := by
  have h3 : 0 < 3 := by decide
  choose P hP_part _ hP_mms using fun i : Fin 3 => exists_isPartition_minimaxShare h3 (c i)
  let raw : Fin 3 → Atom27 → ℝ := compressWeights27 P c
  have hraw_nn : ∀ i idx, 0 ≤ raw i idx := fun i idx => bundleVal_nonneg (hc i) _
  let S : Fin 3 → Fin 3 → ℝ := fun i k => bundleVal (raw i) (atomSlice i k)
  have hS_eq : ∀ i k, S i k = bundleVal (c i) (P i k) :=
    fun i k => bundleVal_compressWeights27_atomSlice hP_part c i k
  have hS_le : ∀ i k, S i k ≤ minimaxShare 3 (c i) := by
    intro i k; rw [hS_eq]; exact hP_mms i k
  -- Normalize each slice `(i, k)`: if `μ_i = minimaxShare 3 (c i) > 0`, divide by `μ_i` and pad
  -- each of the 9 cells in slice `k` by `(1 - S i k / μ_i) / 9 ≥ 0` so the slice sum is `1`!
  let w : Fin 3 → Atom27 → ℝ := fun i idx =>
    if 0 < minimaxShare 3 (c i) then
      raw i idx / minimaxShare 3 (c i) +
        (1 - S i (atomCoord i idx) / minimaxShare 3 (c i)) / 9
    else 1 / 9
  have hw_unit : IsUnitSliceTensor27 w := by
    refine ⟨fun i idx => ?_, fun i k => ?_⟩
    · simp only [w]
      split_ifs with hpos
      · have hdiv_le : S i (atomCoord i idx) / minimaxShare 3 (c i) ≤ 1 :=
          (div_le_one hpos).mpr (hS_le i _)
        have h1 : 0 ≤ raw i idx / minimaxShare 3 (c i) := div_nonneg (hraw_nn i idx) (le_of_lt hpos)
        linarith
      · norm_num
    · simp only [bundleVal, w]
      split_ifs with hpos
      · have hcongr : ∑ idx ∈ atomSlice i k,
            (raw i idx / minimaxShare 3 (c i) +
              (1 - S i (atomCoord i idx) / minimaxShare 3 (c i)) / 9) =
            (∑ idx ∈ atomSlice i k, raw i idx) / minimaxShare 3 (c i) +
              9 * ((1 - S i k / minimaxShare 3 (c i)) / 9) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]
          congr 1
          calc
            ∑ idx ∈ atomSlice i k, (1 - S i (atomCoord i idx) / minimaxShare 3 (c i)) / 9
                = ∑ _idx ∈ atomSlice i k, (1 - S i k / minimaxShare 3 (c i)) / 9 := by
                    refine Finset.sum_congr rfl fun idx hidx => ?_
                    rw [mem_atomSlice.mp hidx]
            _ = 9 * ((1 - S i k / minimaxShare 3 (c i)) / 9) := by
                    rw [Finset.sum_const, card_atomSlice, nsmul_eq_mul]
                    norm_num
        rw [hcongr]
        have hS_def : ∑ idx ∈ atomSlice i k, raw i idx = S i k := rfl
        rw [hS_def]
        linarith
      · simp [card_atomSlice]
  rcases hUnit w hw_unit with ⟨Q, hQ_part, hQ_val⟩
  refine ⟨expandAtom27Partition P Q, isPartition_expandAtom27Partition hP_part hQ_part, fun i => ?_⟩
  rw [expandAtom27Partition, bundleVal_biUnion_atomCell hP_part (c i) (Q i)]
  change ∑ idx ∈ Q i, raw i idx ≤ β * minimaxShare 3 (c i)
  have hmms_nn : 0 ≤ minimaxShare 3 (c i) := minimaxShare_nonneg 3 (hc i)
  rcases eq_or_lt_of_le hmms_nn with hmms0 | hmms_pos
  · -- When `minimaxShare 3 (c i) = 0`, every slice `P i k` has cost `0`, so every cell has cost `0`!
    have hP0 : ∀ k, bundleVal (c i) (P i k) = 0 := by
      intro k
      linarith [hP_mms i k, bundleVal_nonneg (hc i) (P i k), hmms0]
    have htot0 : ∑ e : M, c i e = 0 := by
      rw [← sum_bundleVal_of_isPartition (hP_part i) (c i)]
      simp [hP0]
    have hall0 : ∀ idx ∈ Q i, raw i idx = 0 := by
      intro idx _
      refine le_antisymm ?_ (hraw_nn i idx)
      calc
        raw i idx ≤ bundleVal (c i) Finset.univ :=
          bundleVal_mono (hc i) (Finset.subset_univ _)
        _ = 0 := htot0
    rw [Finset.sum_eq_zero hall0, ← hmms0, mul_zero]
  · calc
      ∑ idx ∈ Q i, raw i idx
          = ∑ idx ∈ Q i, (raw i idx / minimaxShare 3 (c i)) * minimaxShare 3 (c i) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [div_mul_cancel₀ _ (ne_of_gt hmms_pos)]
      _ ≤ ∑ idx ∈ Q i, w i idx * minimaxShare 3 (c i) := by
              refine Finset.sum_le_sum fun idx _ => ?_
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hmms_pos)
              simp only [w, hmms_pos, ↓reduceIte]
              have hdiv_le : S i (atomCoord i idx) / minimaxShare 3 (c i) ≤ 1 :=
                (div_le_one hmms_pos).mpr (hS_le i _)
              linarith
      _ = bundleVal (w i) (Q i) * minimaxShare 3 (c i) := by
              simp [bundleVal, Finset.sum_mul]
      _ ≤ β * minimaxShare 3 (c i) :=
              mul_le_mul_of_nonneg_right (hQ_val i) (le_of_lt hmms_pos)

end CompactPolytopeReduction

section HardSlicePolytope

/-- Coordinatewise action of three `Fin 3` permutations on `Atom27 = Fin 3 × Fin 3 × Fin 3`. -/
def permAtom27 (σ : Fin 3 → Equiv.Perm (Fin 3)) : Equiv.Perm Atom27 :=
  (σ 0).prodCongr ((σ 1).prodCongr (σ 2))

lemma atomCoord_permAtom27 (σ : Fin 3 → Equiv.Perm (Fin 3)) (i : Fin 3) (idx : Atom27) :
    atomCoord i (permAtom27 σ idx) = σ i (atomCoord i idx) := by
  rcases idx with ⟨r, c, l⟩
  fin_cases i <;> rfl

lemma map_permAtom27_atomSlice (σ : Fin 3 → Equiv.Perm (Fin 3)) (i m : Fin 3) :
    (atomSlice i m).map (permAtom27 σ).toEmbedding = atomSlice i (σ i m) := by
  ext idx
  simp only [Finset.mem_map_equiv, mem_atomSlice]
  constructor
  · intro h
    have h1 := atomCoord_permAtom27 σ i ((permAtom27 σ).symm idx)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, h]
  · intro h
    have h1 := atomCoord_permAtom27 σ i ((permAtom27 σ).symm idx)
    simp only [Equiv.apply_symm_apply] at h1
    exact (σ i).injective (h1.symm.trans h)

/-- Cyclic shift permutation `x ↦ x + d` on `Fin 3` placing divider `d` at `0` and the other two
agents at `1` and `2`. -/
private def shiftFin3Perm (d : Fin 3) : Equiv.Perm (Fin 3) where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d

private lemma eq_add_one_or_add_two_of_ne (d j : Fin 3) (h : d ≠ j) :
    j = d + 1 ∨ j = d + 2 := by
  fin_cases d <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- The symmetry-broken **hard-slice 27-atom polytope** for 3-agent additive goods at ratio `α`:
every agent's three slices sum to `1`, and for every divider `d` and other agent `j ≠ d`, both
slices `1` and `2` of `d` have `j`-value strictly below `α` (forcing all value concentration onto
the `(0, ·, ·)`, `(·, 0, ·)`, `(·, ·, 0)` faces). -/
def IsHardSliceTensor27Goods (α : ℝ) (w : Fin 3 → Atom27 → ℝ) : Prop :=
  IsUnitSliceTensor27 w ∧
    ∀ (d j : Fin 3), d ≠ j →
      bundleVal (w j) (atomSlice d 1) < α ∧ bundleVal (w j) (atomSlice d 2) < α

/-- The symmetry-broken **hard-slice 27-atom polytope** for 3-agent additive chores at ratio `β`:
every agent's three slices sum to `1`, and for every divider `d` and other agent `j ≠ d`, both
slices `1` and `2` of `d` have `j`-cost strictly above `β`. -/
def IsHardSliceTensor27Chores (β : ℝ) (w : Fin 3 → Atom27 → ℝ) : Prop :=
  IsUnitSliceTensor27 w ∧
    ∀ (d j : Fin 3), d ≠ j →
      β < bundleVal (w j) (atomSlice d 1) ∧ β < bundleVal (w j) (atomSlice d 2)

/-- **Master Reduction of 3-Agent Additive Goods MMS to `IsHardSliceTensor27Goods`**:
For `α ≤ 1`, if every `w` in the compact symmetry-broken polytope `IsHardSliceTensor27Goods α w`
admits a 3-partition giving all three agents `≥ α`, then *every* nonnegative 3-agent additive goods
instance over *any* finite item set `M` admits an `α`-MMS allocation. -/
theorem exists_alphaMMSGoods_of_hardSliceTensor27 {α : ℝ} (hα1 : α ≤ 1)
    (hHard : ∀ w : Fin 3 → Atom27 → ℝ, IsHardSliceTensor27Goods α w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i))
    {M : Type*} [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ)
    (hv : ∀ (i : Fin 3) (e : M), 0 ≤ v i e) :
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A := by
  refine exists_alphaMMSGoods_of_unitSliceTensor27 (fun w hw => ?_) v hv
  by_contra hno
  -- For each divider `d : Fin 3`, find the unique slice `k d` that can reach `α` for `d + 1` or `d + 2`.
  have hex_slice : ∀ d : Fin 3, ∃ kd : Fin 3,
      ∀ (j k : Fin 3), d ≠ j → k ≠ kd → bundleVal (w j) (atomSlice d k) < α := by
    intro d
    let j₁ : Fin 3 := d + 1
    let j₂ : Fin 3 := d + 2
    let π : Equiv.Perm (Fin 3) := shiftFin3Perm d
    have hπ0 : π 0 = d := by simp [π, shiftFin3Perm]
    have hπ1 : π 1 = j₁ := by simp [π, shiftFin3Perm, j₁, add_comm]
    have hπ2 : π 2 = j₂ := by simp [π, shiftFin3Perm, j₂, add_comm]
    have hsum1 : ∑ k : Fin 3, bundleVal (w j₁) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₁), hw.sum_univ_eq_three j₁]
    have hsum2 : ∑ k : Fin 3, bundleVal (w j₂) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₂), hw.sum_univ_eq_three j₂]
    have hex1 : ∃ kd : Fin 3, α ≤ bundleVal (w j₁) (atomSlice d kd) := by
      by_contra hall1
      push Not at hall1
      have : bundleVal (w j₁) (atomSlice d 0) + bundleVal (w j₁) (atomSlice d 1) +
          bundleVal (w j₁) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum1
      linarith [hall1 0, hall1 1, hall1 2]
    have hex2 : ∃ kd' : Fin 3, α ≤ bundleVal (w j₂) (atomSlice d kd') := by
      by_contra hall2
      push Not at hall2
      have : bundleVal (w j₂) (atomSlice d 0) + bundleVal (w j₂) (atomSlice d 1) +
          bundleVal (w j₂) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum2
      linarith [hall2 0, hall2 1, hall2 2]
    rcases hex1 with ⟨kd, hkd1⟩
    rcases hex2 with ⟨kd', hkd2⟩
    have hd_ok : ∀ k : Fin 3, α ≤ bundleVal (w (π 0)) (atomSlice d k) := by
      intro k; rw [hπ0, hw.2 d k]; exact hα1
    have hkd_eq : kd' = kd := by
      by_contra hne
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hne)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hkd2))
    rw [hkd_eq] at hkd2
    refine ⟨kd, fun j k hdj hkk => ?_⟩
    rcases eq_add_one_or_add_two_of_ne d j hdj with rfl | rfl
    · by_contra hge
      push Not at hge
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok hkk
        (by simpa [hπ1] using hge) (by simpa [hπ2] using hkd2))
    · by_contra hge
      push Not at hge
      exact hno (exists_three_agent_of_distinct_bundles_goods w (fun _ => α) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hkk)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hge))
  choose kd hkd using hex_slice
  let σ : Fin 3 → Equiv.Perm (Fin 3) := fun d => Equiv.swap 0 (kd d)
  let Φ : Equiv.Perm Atom27 := permAtom27 σ
  let w' : Fin 3 → Atom27 → ℝ := fun i idx => w i (Φ idx)
  have hw'_hard : IsHardSliceTensor27Goods α w' := by
    refine ⟨⟨fun i idx => hw.1 i (Φ idx), fun i m => ?_⟩, fun d j hdj => ⟨?_, ?_⟩⟩
    · rw [← bundleVal_map Φ (w i) (atomSlice i m), map_permAtom27_atomSlice]
      exact hw.2 i (σ i m)
    · rw [← bundleVal_map Φ (w j) (atomSlice d 1), map_permAtom27_atomSlice]
      refine hkd d j (σ d 1) hdj ?_
      have hne0 : (1 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
    · rw [← bundleVal_map Φ (w j) (atomSlice d 2), map_permAtom27_atomSlice]
      refine hkd d j (σ d 2) hdj ?_
      have hne0 : (2 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
  rcases hHard w' hw'_hard with ⟨Q', hQ'_part, hQ'_val⟩
  refine hno ⟨mapPartition Φ Q', isPartition_mapPartition Φ hQ'_part, fun i => ?_⟩
  rw [mapPartition, bundleVal_map]
  exact hQ'_val i

/-- **Master Reduction of 3-Agent Additive Chores MMS to `IsHardSliceTensor27Chores`**:
For `1 ≤ β`, if every `w` in the compact symmetry-broken polytope `IsHardSliceTensor27Chores β w`
admits a 3-partition giving all three agents cost `≤ β`, then *every* nonnegative 3-agent additive
chores instance over *any* finite chore set `M` admits a `β`-MMS allocation. -/
theorem exists_betaMMSChores_of_hardSliceTensor27 {β : ℝ} (hβ1 : 1 ≤ β)
    (hHard : ∀ w : Fin 3 → Atom27 → ℝ, IsHardSliceTensor27Chores β w →
      ∃ Q : Fin 3 → Finset Atom27, IsPartition 3 Q ∧ ∀ i : Fin 3, bundleVal (w i) (Q i) ≤ β)
    {M : Type*} [Fintype M] [DecidableEq M] (c : Fin 3 → M → ℝ)
    (hc : ∀ (i : Fin 3) (e : M), 0 ≤ c i e) :
    ∃ A : Fin 3 → Finset M, IsBetaMMSChores β c A := by
  refine exists_betaMMSChores_of_unitSliceTensor27 (fun w hw => ?_) c hc
  by_contra hno
  have hex_slice : ∀ d : Fin 3, ∃ kd : Fin 3,
      ∀ (j k : Fin 3), d ≠ j → k ≠ kd → β < bundleVal (w j) (atomSlice d k) := by
    intro d
    let j₁ : Fin 3 := d + 1
    let j₂ : Fin 3 := d + 2
    let π : Equiv.Perm (Fin 3) := shiftFin3Perm d
    have hπ0 : π 0 = d := by simp [π, shiftFin3Perm]
    have hπ1 : π 1 = j₁ := by simp [π, shiftFin3Perm, j₁, add_comm]
    have hπ2 : π 2 = j₂ := by simp [π, shiftFin3Perm, j₂, add_comm]
    have hsum1 : ∑ k : Fin 3, bundleVal (w j₁) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₁), hw.sum_univ_eq_three j₁]
    have hsum2 : ∑ k : Fin 3, bundleVal (w j₂) (atomSlice d k) = 3 := by
      rw [sum_bundleVal_of_isPartition (isPartition_atomSlice d) (w j₂), hw.sum_univ_eq_three j₂]
    have hex1 : ∃ kd : Fin 3, bundleVal (w j₁) (atomSlice d kd) ≤ β := by
      by_contra hall1
      push Not at hall1
      have : bundleVal (w j₁) (atomSlice d 0) + bundleVal (w j₁) (atomSlice d 1) +
          bundleVal (w j₁) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum1
      linarith [hall1 0, hall1 1, hall1 2]
    have hex2 : ∃ kd' : Fin 3, bundleVal (w j₂) (atomSlice d kd') ≤ β := by
      by_contra hall2
      push Not at hall2
      have : bundleVal (w j₂) (atomSlice d 0) + bundleVal (w j₂) (atomSlice d 1) +
          bundleVal (w j₂) (atomSlice d 2) = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum2
      linarith [hall2 0, hall2 1, hall2 2]
    rcases hex1 with ⟨kd, hkd1⟩
    rcases hex2 with ⟨kd', hkd2⟩
    have hd_ok : ∀ k : Fin 3, bundleVal (w (π 0)) (atomSlice d k) ≤ β := by
      intro k; rw [hπ0, hw.2 d k]; exact hβ1
    have hkd_eq : kd' = kd := by
      by_contra hne
      exact hno (exists_three_agent_of_distinct_bundles_chores w (fun _ => β) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hne)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hkd2))
    rw [hkd_eq] at hkd2
    refine ⟨kd, fun j k hdj hkk => ?_⟩
    rcases eq_add_one_or_add_two_of_ne d j hdj with rfl | rfl
    · by_contra hle
      push Not at hle
      exact hno (exists_three_agent_of_distinct_bundles_chores w (fun _ => β) π
        (isPartition_atomSlice d) hd_ok hkk
        (by simpa [hπ1] using hle) (by simpa [hπ2] using hkd2))
    · by_contra hle
      push Not at hle
      exact hno (exists_three_agent_of_distinct_bundles_chores w (fun _ => β) π
        (isPartition_atomSlice d) hd_ok (Ne.symm hkk)
        (by simpa [hπ1] using hkd1) (by simpa [hπ2] using hle))
  choose kd hkd using hex_slice
  let σ : Fin 3 → Equiv.Perm (Fin 3) := fun d => Equiv.swap 0 (kd d)
  let Φ : Equiv.Perm Atom27 := permAtom27 σ
  let w' : Fin 3 → Atom27 → ℝ := fun i idx => w i (Φ idx)
  have hw'_hard : IsHardSliceTensor27Chores β w' := by
    refine ⟨⟨fun i idx => hw.1 i (Φ idx), fun i m => ?_⟩, fun d j hdj => ⟨?_, ?_⟩⟩
    · rw [← bundleVal_map Φ (w i) (atomSlice i m), map_permAtom27_atomSlice]
      exact hw.2 i (σ i m)
    · rw [← bundleVal_map Φ (w j) (atomSlice d 1), map_permAtom27_atomSlice]
      refine hkd d j (σ d 1) hdj ?_
      have hne0 : (1 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
    · rw [← bundleVal_map Φ (w j) (atomSlice d 2), map_permAtom27_atomSlice]
      refine hkd d j (σ d 2) hdj ?_
      have hne0 : (2 : Fin 3) ≠ 0 := by decide
      exact fun h => hne0 ((σ d).injective (h.trans (Equiv.swap_apply_left 0 (kd d)).symm))
  rcases hHard w' hw'_hard with ⟨Q', hQ'_part, hQ'_val⟩
  refine hno ⟨mapPartition Φ Q', isPartition_mapPartition Φ hQ'_part, fun i => ?_⟩
  rw [mapPartition, bundleVal_map]
  exact hQ'_val i

end HardSlicePolytope

end TruthMines.ThreeAgentMMS
