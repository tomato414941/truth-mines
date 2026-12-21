-- SPDX-License-Identifier: MIT
import TruthMines.HigherDimAreaLaw.Defs

/-!
# Dimension-Free Discrete Box Minority–Perimeter Isoperimetry

Proves the discrete cube product and minority–perimeter inequalities on `ℤ^d` with a
**dimension-free** linear constant in the cube side length `u`:

- `gridCube o u`: the discrete `d`-cube `∏_{a=1}^d [o_a, o_a + u) ∩ ℤ^d` of side `u` at origin `o`,
  with `(gridCube o u).card = u ^ d`.
- `gridCube_card_mul_sdiff_le_edgeBoundary`: for every `d : ℕ`, `u : ℕ`, `o : Site d`, and
  `E ⊆ gridCube o u`,
  `E.card * (gridCube o u \ E).card ≤ u ^ (d + 1) * (edgeBoundary (gridCube o u) E).card`.
- `gridCube_min_card_sdiff_le_edgeBoundary`: for every `1 ≤ u` and `E ⊆ gridCube o u`,
  `min E.card (gridCube o u \ E).card ≤ 2 * u * (edgeBoundary (gridCube o u) E).card`.

This dimension-free bound (`2 * u * |∂_Q E|`, independent of `d`) drives the majority-sorting
subdivision bound in the higher-dimensional entanglement area-law bootstrap (`Bootstrap.lean`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.HigherDimAreaLaw

/-- Index cube `(Fin d → Fin u)` used for clean inductive slice decomposition. -/
private abbrev IdxCube (d u : ℕ) : Type := Fin d → Fin u

private def idxDistL1 {d u : ℕ} (f g : IdxCube d u) : ℕ :=
  ∑ a : Fin d, ((f a : ℤ) - (g a : ℤ)).natAbs

private def idxBoundary {d u : ℕ} (E : Finset (IdxCube d u)) :
    Finset (IdxCube d u × IdxCube d u) :=
  (E ×ˢ (Finset.univ \ E)).filter fun p => idxDistL1 p.1 p.2 = 1

private def sliceCons {d u : ℕ} (k : Fin u) (z : IdxCube d u) : IdxCube (d + 1) u :=
  Fin.cases k (fun i => z i)

@[simp]
private theorem sliceCons_zero {d u : ℕ} (k : Fin u) (z : IdxCube d u) :
    sliceCons k z 0 = k := rfl

@[simp]
private theorem sliceCons_succ {d u : ℕ} (k : Fin u) (z : IdxCube d u) (i : Fin d) :
    sliceCons k z i.succ = z i := rfl

private theorem sliceCons_eta {d u : ℕ} (x : IdxCube (d + 1) u) :
    sliceCons (x 0) (fun i => x i.succ) = x := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro i; rfl

private def sliceEquiv (d u : ℕ) : (Fin u × IdxCube d u) ≃ IdxCube (d + 1) u where
  toFun p := sliceCons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by
    rcases p with ⟨k, z⟩
    ext <;> rfl
  right_inv x := sliceCons_eta x

private theorem idxDistL1_sliceCons {d u : ℕ} (k₁ k₂ : Fin u) (z₁ z₂ : IdxCube d u) :
    idxDistL1 (sliceCons k₁ z₁) (sliceCons k₂ z₂) =
      ((k₁ : ℤ) - (k₂ : ℤ)).natAbs + idxDistL1 z₁ z₂ := by
  unfold idxDistL1
  rw [Fin.sum_univ_succ]
  rfl

private def sliceSet {d u : ℕ} (E : Finset (IdxCube (d + 1) u)) (k : Fin u) :
    Finset (IdxCube d u) :=
  Finset.univ.filter fun z => sliceCons k z ∈ E

private theorem card_E_eq_sum_sliceSet {d u : ℕ} (E : Finset (IdxCube (d + 1) u)) :
    E.card = ∑ k : Fin u, (sliceSet E k).card := by
  let embSlice (k : Fin u) : IdxCube d u ↪ IdxCube (d + 1) u :=
    ⟨sliceCons k, fun z₁ z₂ h => by funext i; simpa using congrFun h i.succ⟩
  have heq : E = (Finset.univ.biUnion fun k : Fin u => (sliceSet E k).map (embSlice k)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      sliceSet, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨x 0, fun i => x i.succ, by simpa [sliceCons_eta] using hx, sliceCons_eta x⟩
    · rintro ⟨k, z, hz, rfl⟩
      exact hz
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => Finset.card_map _
  · intro k₁ _ k₂ _ hne
    change Disjoint ((sliceSet E k₁).map (embSlice k₁)) ((sliceSet E k₂).map (embSlice k₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨z₁, _, rfl⟩
    rcases hx₂ with ⟨z₂, _, heq'⟩
    have h0 : (embSlice k₂ z₂) 0 = (embSlice k₁ z₁) 0 := congrFun heq' 0
    simp [embSlice] at h0
    exact hne h0.symm

private theorem natAbs_sub_le_sum_Ico (a : ℕ → ℤ) :
    ∀ {i j : ℕ}, i ≤ j →
      (a i - a j).natAbs ≤ ∑ k ∈ Finset.Ico i j, (a k - a (k + 1)).natAbs
  | i, 0, hij => by
      have hi : i = 0 := by omega
      subst hi
      simp
  | i, j + 1, hij => by
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · simp
      · have hij' : i ≤ j := by omega
        rw [Finset.sum_Ico_succ_top hij']
        have hih := natAbs_sub_le_sum_Ico a hij'
        have htri : (a i - a (j + 1)).natAbs ≤
            (a i - a j).natAbs + (a j - a (j + 1)).natAbs := by
          have h1 : a i - a (j + 1) = (a i - a j) + (a j - a (j + 1)) := by ring
          rw [h1]
          exact Int.natAbs_add_le _ _
        omega

private theorem natAbs_sub_le_sum_range (a : ℕ → ℤ) {u i j : ℕ} (hi : i < u) (hj : j < u) :
    (a i - a j).natAbs ≤ ∑ k ∈ Finset.range (u - 1), (a k - a (k + 1)).natAbs := by
  wlog hij : i ≤ j generalizing i j
  · have hswap : (a i - a j).natAbs = (a j - a i).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [hswap]
    exact this hj hi (by omega)
  calc (a i - a j).natAbs
      ≤ ∑ k ∈ Finset.Ico i j, (a k - a (k + 1)).natAbs := natAbs_sub_le_sum_Ico a hij
    _ ≤ ∑ k ∈ Finset.range (u - 1), (a k - a (k + 1)).natAbs := by
        refine Finset.sum_le_sum_of_subset fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega

private theorem natAbs_card_sub_le_sdiff_add {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A.card : ℤ) - (B.card : ℤ)).natAbs ≤ (A \ B).card + (B \ A).card := by
  have h1 : A.card ≤ (A \ B).card + B.card := by
    calc A.card ≤ (A \ B ∪ B).card := Finset.card_le_card fun x hx => by
          by_cases hxb : x ∈ B <;> simp [hx, hxb]
      _ ≤ (A \ B).card + B.card := Finset.card_union_le _ _
  have h2 : B.card ≤ (B \ A).card + A.card := by
    calc B.card ≤ (B \ A ∪ A).card := Finset.card_le_card fun x hx => by
          by_cases hxa : x ∈ A <;> simp [hx, hxa]
      _ ≤ (B \ A).card + A.card := Finset.card_union_le _ _
  omega

private def embH {d u : ℕ} (k : Fin u) :
    (IdxCube d u × IdxCube d u) ↪ (IdxCube (d + 1) u × IdxCube (d + 1) u) where
  toFun p := (sliceCons k p.1, sliceCons k p.2)
  inj' p q h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa using congrFun h1 i.succ
    · simpa using congrFun h2 i.succ

private def mkUp {d u : ℕ} (k₀ k₁ : Fin u) :
    IdxCube d u ↪ (IdxCube (d + 1) u × IdxCube (d + 1) u) where
  toFun z := (sliceCons k₀ z, sliceCons k₁ z)
  inj' z₁ z₂ h := funext fun i => by simpa using congrFun (Prod.mk.inj h).1 i.succ

@[simp]
private theorem mkUp_apply {d u : ℕ} (k₀ k₁ : Fin u) (z : IdxCube d u) :
    mkUp k₀ k₁ z = (sliceCons k₀ z, sliceCons k₁ z) := rfl

private theorem idxBoundary_slice_le {d u : ℕ} (E : Finset (IdxCube (d + 1) u)) :
    (∑ k : Fin u, (idxBoundary (sliceSet E k)).card) +
      (∑ k ∈ (Finset.range (u - 1)).attach,
        let hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
        let hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
        ((sliceSet E ⟨k.1, hk0⟩ \ sliceSet E ⟨k.1 + 1, hk1⟩).card +
         (sliceSet E ⟨k.1 + 1, hk1⟩ \ sliceSet E ⟨k.1, hk0⟩).card)) ≤
      (idxBoundary E).card := by
  let Bhoriz := (idxBoundary E).filter fun p => p.1 0 = p.2 0
  let Bvert := (idxBoundary E).filter fun p => ¬ (p.1 0 = p.2 0)
  have hsplit : (idxBoundary E).card = Bhoriz.card + Bvert.card :=
    (Finset.card_filter_add_card_filter_not
      (s := idxBoundary E) (fun p => p.1 0 = p.2 0)).symm
  have hhoriz : (∑ k : Fin u, (idxBoundary (sliceSet E k)).card) ≤ Bhoriz.card := by
    have hsub : (Finset.univ.biUnion fun k : Fin u =>
        (idxBoundary (sliceSet E k)).map (embH k)) ⊆ Bhoriz := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hp
      rcases hp with ⟨k, ⟨z₁, z₂⟩, hz, rfl⟩
      simp only [idxBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, sliceSet] at hz
      change (sliceCons k z₁, sliceCons k z₂) ∈ Bhoriz
      simp only [Bhoriz, Finset.mem_filter, idxBoundary, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, sliceCons_zero, and_true]
      refine ⟨⟨hz.1.1, hz.1.2⟩, ?_⟩
      rw [idxDistL1_sliceCons, sub_self, Int.natAbs_zero, zero_add]
      exact hz.2
    calc (∑ k : Fin u, (idxBoundary (sliceSet E k)).card)
        = (Finset.univ.biUnion fun k : Fin u =>
            (idxBoundary (sliceSet E k)).map (embH k)).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun k _ => (Finset.card_map _).symm
          · intro k₁ _ k₂ _ hne
            change Disjoint ((idxBoundary (sliceSet E k₁)).map (embH k₁))
              ((idxBoundary (sliceSet E k₂)).map (embH k₂))
            rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            rw [Finset.mem_map] at hp₁ hp₂
            rcases hp₁ with ⟨q₁, _, rfl⟩
            rcases hp₂ with ⟨q₂, _, heq⟩
            have h0 : (embH k₂ q₂).1 0 = (embH k₁ q₁).1 0 := congrFun (Prod.mk.inj heq).1 0
            simp [embH] at h0
            exact hne h0.symm
      _ ≤ Bhoriz.card := Finset.card_le_card hsub
  have hvert : (∑ k ∈ (Finset.range (u - 1)).attach,
        let hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
        let hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
        ((sliceSet E ⟨k.1, hk0⟩ \ sliceSet E ⟨k.1 + 1, hk1⟩).card +
         (sliceSet E ⟨k.1 + 1, hk1⟩ \ sliceSet E ⟨k.1, hk0⟩).card)) ≤ Bvert.card := by
    let piece (k : {k // k ∈ Finset.range (u - 1)}) :
        Finset (IdxCube (d + 1) u × IdxCube (d + 1) u) :=
      let hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
      let hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
      ((sliceSet E ⟨k.1, hk0⟩ \ sliceSet E ⟨k.1 + 1, hk1⟩).map (mkUp ⟨k.1, hk0⟩ ⟨k.1 + 1, hk1⟩)) ∪
      ((sliceSet E ⟨k.1 + 1, hk1⟩ \ sliceSet E ⟨k.1, hk0⟩).map (mkUp ⟨k.1 + 1, hk1⟩ ⟨k.1, hk0⟩))
    have hpiece_mem : ∀ k ∈ (Finset.range (u - 1)).attach, ∀ p ∈ piece k,
        p ∈ Bvert ∧ min (p.1 0).1 (p.2 0).1 = k.1 := by
      intro k _ p hp
      have hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
      have hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
      simp only [piece, Finset.mem_union, Finset.mem_map] at hp
      rcases hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · simp only [Finset.mem_sdiff, sliceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        change (sliceCons ⟨k.1, hk0⟩ z, sliceCons ⟨k.1 + 1, hk1⟩ z) ∈ Bvert ∧
          min ((sliceCons ⟨k.1, hk0⟩ z) 0).1 ((sliceCons ⟨k.1 + 1, hk1⟩ z) 0).1 = k.1
        refine ⟨?_, by simp⟩
        simp only [Bvert, Finset.mem_filter, idxBoundary, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and, sliceCons_zero]
        refine ⟨⟨⟨hz.1, hz.2⟩, ?_⟩, ?_⟩
        · rw [idxDistL1_sliceCons]
          have hself : idxDistL1 z z = 0 := by simp [idxDistL1]
          rw [hself, add_zero]
          simp
        · intro h0
          have := congrArg Fin.val h0
          simp at this
      · simp only [Finset.mem_sdiff, sliceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        change (sliceCons ⟨k.1 + 1, hk1⟩ z, sliceCons ⟨k.1, hk0⟩ z) ∈ Bvert ∧
          min ((sliceCons ⟨k.1 + 1, hk1⟩ z) 0).1 ((sliceCons ⟨k.1, hk0⟩ z) 0).1 = k.1
        refine ⟨?_, by simp⟩
        simp only [Bvert, Finset.mem_filter, idxBoundary, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and, sliceCons_zero]
        refine ⟨⟨⟨hz.1, hz.2⟩, ?_⟩, ?_⟩
        · rw [idxDistL1_sliceCons]
          have hself : idxDistL1 z z = 0 := by simp [idxDistL1]
          rw [hself, add_zero]
          simp
        · intro h0
          have := congrArg Fin.val h0
          simp at this
    have hpiece_card : ∀ k : {k // k ∈ Finset.range (u - 1)},
        (piece k).card =
          let hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
          let hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
          ((sliceSet E ⟨k.1, hk0⟩ \ sliceSet E ⟨k.1 + 1, hk1⟩).card +
           (sliceSet E ⟨k.1 + 1, hk1⟩ \ sliceSet E ⟨k.1, hk0⟩).card) := by
      intro k
      have hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
      have hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
      dsimp only [piece]
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨z₁, _, rfl⟩
      rcases hp₂ with ⟨z₂, _, heq⟩
      have h0 : ((mkUp ⟨k.1 + 1, hk1⟩ ⟨k.1, hk0⟩ z₂).1 0).1 =
          ((mkUp ⟨k.1, hk0⟩ ⟨k.1 + 1, hk1⟩ z₁).1 0).1 :=
        congrArg Fin.val (congrFun (Prod.mk.inj heq).1 0)
      simp at h0
    calc _ = ∑ k ∈ (Finset.range (u - 1)).attach, (piece k).card :=
          Finset.sum_congr rfl fun k _ => (hpiece_card k).symm
      _ = ((Finset.range (u - 1)).attach.biUnion piece).card := by
          rw [Finset.card_biUnion]
          intro k₁ hk₁ k₂ hk₂ hne
          change Disjoint (piece k₁) (piece k₂)
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          have hm₁ := (hpiece_mem k₁ hk₁ p hp₁).2
          have hm₂ := (hpiece_mem k₂ hk₂ p hp₂).2
          apply hne
          ext
          omega
      _ ≤ Bvert.card := by
          refine Finset.card_le_card fun p hp => ?_
          rw [Finset.mem_biUnion] at hp
          rcases hp with ⟨k, hk, hpk⟩
          exact (hpiece_mem k hk p hpk).1
  omega

private theorem idxCube_isoperimetry :
    ∀ (d u : ℕ) (E : Finset (IdxCube d u)),
      E.card * (Finset.univ \ E).card ≤ u ^ (d + 1) * (idxBoundary E).card
  | 0, u, E => by
      have hcard : (Finset.univ : Finset (IdxCube 0 u)).card = 1 := by simp [IdxCube]
      have hsum : E.card + (Finset.univ \ E).card = 1 := by
        rw [← hcard]
        exact Finset.card_add_card_compl E
      have hzero : E.card * (Finset.univ \ E).card = 0 := by
        rcases (by omega : E.card = 0 ∨ (Finset.univ \ E).card = 0) with h | h
        · rw [h, Nat.zero_mul]
        · rw [h, Nat.mul_zero]
      rw [hzero]
      exact Nat.zero_le _
  | d + 1, u, E => by
      let a : ℕ → ℤ := fun k =>
        if hk : k < u then ((sliceSet E ⟨k, hk⟩).card : ℤ) else 0
      have hcard_d : (Finset.univ : Finset (IdxCube d u)).card = u ^ d := by simp [IdxCube]
      have hcard_d1 : (Finset.univ : Finset (IdxCube (d + 1) u)).card = u ^ (d + 1) := by
        simp [IdxCube]
      have hsdiff_slice : ∀ k : Fin u,
          (Finset.univ \ sliceSet E k).card = u ^ d - (sliceSet E k).card := by
        intro k
        have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (sliceSet E k))
        simpa [hcard_d] using h1
      have hsdiff_E : (Finset.univ \ E).card =
          ∑ j : Fin u, (u ^ d - (sliceSet E j).card) := by
        have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ E)
        rw [hcard_d1, card_E_eq_sum_sliceSet E] at h1
        have h2 : ∑ j : Fin u, (sliceSet E j).card ≤ ∑ _j : Fin u, u ^ d :=
          Finset.sum_le_sum fun j _ => by
            rw [← hcard_d]
            exact Finset.card_le_univ _
        have h3 : (∑ j : Fin u, (u ^ d - (sliceSet E j).card)) +
            (∑ j : Fin u, (sliceSet E j).card) = u ^ (d + 1) := by
          rw [← Finset.sum_add_distrib]
          calc (∑ j : Fin u, ((u ^ d - (sliceSet E j).card) + (sliceSet E j).card))
              = ∑ _j : Fin u, u ^ d := Finset.sum_congr rfl fun j _ => by
                  have hle : (sliceSet E j).card ≤ u ^ d := by
                    rw [← hcard_d]; exact Finset.card_le_univ _
                  omega
            _ = u * u ^ d := by simp
            _ = u ^ (d + 1) := by ring
        omega
      let S_diff : ℕ := ∑ k ∈ Finset.range (u - 1), (a k - a (k + 1)).natAbs
      have hS_le_vert : S_diff ≤ ∑ k ∈ (Finset.range (u - 1)).attach,
          let hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
          let hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
          ((sliceSet E ⟨k.1, hk0⟩ \ sliceSet E ⟨k.1 + 1, hk1⟩).card +
           (sliceSet E ⟨k.1 + 1, hk1⟩ \ sliceSet E ⟨k.1, hk0⟩).card) := by
        dsimp only [S_diff]
        rw [← Finset.sum_attach (Finset.range (u - 1)) (fun k => (a k - a (k + 1)).natAbs)]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk0 : k.1 < u := by have := Finset.mem_range.mp k.2; omega
        have hk1 : k.1 + 1 < u := by have := Finset.mem_range.mp k.2; omega
        have ha0 : a k.1 = ((sliceSet E ⟨k.1, hk0⟩).card : ℤ) := by simp [a, hk0]
        have ha1 : a (k.1 + 1) = ((sliceSet E ⟨k.1 + 1, hk1⟩).card : ℤ) := by simp [a, hk1]
        rw [ha0, ha1]
        exact natAbs_card_sub_le_sdiff_add _ _
      have hpair : ∀ i j : Fin u,
          (sliceSet E i).card * (u ^ d - (sliceSet E j).card) ≤
            (sliceSet E i).card * (u ^ d - (sliceSet E i).card) + u ^ d * S_diff := by
        intro i j
        have hai_le : (sliceSet E i).card ≤ u ^ d := by
          rw [← hcard_d]; exact Finset.card_le_univ _
        have haj_le : (sliceSet E j).card ≤ u ^ d := by
          rw [← hcard_d]; exact Finset.card_le_univ _
        have hdiff_ij : ((sliceSet E i).card : ℤ) - ((sliceSet E j).card : ℤ) =
            a i.1 - a j.1 := by
          simp [a, i.2, j.2]
        have habs_le : (((sliceSet E i).card : ℤ) - ((sliceSet E j).card : ℤ)).natAbs ≤ S_diff := by
          rw [hdiff_ij]
          exact natAbs_sub_le_sum_range a i.2 j.2
        have hsub_le : u ^ d - (sliceSet E j).card ≤
            (u ^ d - (sliceSet E i).card) +
              (((sliceSet E i).card : ℤ) - ((sliceSet E j).card : ℤ)).natAbs := by
          omega
        calc (sliceSet E i).card * (u ^ d - (sliceSet E j).card)
            ≤ (sliceSet E i).card * ((u ^ d - (sliceSet E i).card) + S_diff) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (sliceSet E i).card * (u ^ d - (sliceSet E i).card) +
              (sliceSet E i).card * S_diff := Nat.mul_add _ _ _
          _ ≤ (sliceSet E i).card * (u ^ d - (sliceSet E i).card) + u ^ d * S_diff :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hai_le) _
      calc E.card * (Finset.univ \ E).card
          = (∑ i : Fin u, (sliceSet E i).card) *
              (∑ j : Fin u, (u ^ d - (sliceSet E j).card)) := by
            rw [card_E_eq_sum_sliceSet, hsdiff_E]
        _ = ∑ i : Fin u, ∑ j : Fin u,
              (sliceSet E i).card * (u ^ d - (sliceSet E j).card) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin u, ∑ _j : Fin u,
              ((sliceSet E i).card * (u ^ d - (sliceSet E i).card) + u ^ d * S_diff) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
        _ = u * (∑ i : Fin u, (sliceSet E i).card * (Finset.univ \ sliceSet E i).card) +
              u ^ (d + 2) * S_diff := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsdiff_slice]
            ring
        _ ≤ u * (∑ i : Fin u, u ^ (d + 1) * (idxBoundary (sliceSet E i)).card) +
              u ^ (d + 2) * S_diff := by
            refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
            exact Finset.sum_le_sum fun i _ => idxCube_isoperimetry d u (sliceSet E i)
        _ = u ^ (d + 2) * ((∑ i : Fin u, (idxBoundary (sliceSet E i)).card) + S_diff) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ u ^ (d + 2) * (idxBoundary E).card := by
            refine Nat.mul_le_mul_left _ ?_
            exact le_trans (Nat.add_le_add_left hS_le_vert _) (idxBoundary_slice_le E)

/-- Embedding `(Fin d → Fin u) ↪ Site d` sending `f` to `a ↦ o a + f a`. -/
def embedCube {d u : ℕ} (o : Site d) : (Fin d → Fin u) ↪ Site d where
  toFun f a := o a + (f a : ℤ)
  inj' f g h := by
    funext a
    have ha := congrFun h a
    dsimp at ha
    ext
    omega

@[simp]
theorem embedCube_apply {d u : ℕ} (o : Site d) (f : Fin d → Fin u) (a : Fin d) :
    embedCube o f a = o a + (f a : ℤ) := rfl

/-- Discrete `d`-cube `∏_{a=1}^d [o_a, o_a + u) ∩ ℤ^d` of side length `u` at origin `o`. -/
def gridCube {d : ℕ} (o : Site d) (u : ℕ) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d → Fin u)).map (embedCube o)

@[simp]
theorem card_gridCube {d : ℕ} (o : Site d) (u : ℕ) :
    (gridCube o u).card = u ^ d := by
  simp [gridCube]

theorem mem_gridCube {d : ℕ} (o : Site d) (u : ℕ) (x : Site d) :
    x ∈ gridCube o u ↔ ∀ a : Fin d, o a ≤ x a ∧ x a < o a + (u : ℤ) := by
  simp only [gridCube, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩ a
    simp only [embedCube_apply]
    exact ⟨by omega, by have := (f a).2; omega⟩
  · intro hx
    refine ⟨fun a => ⟨(x a - o a).toNat, ?_⟩, ?_⟩
    · have := hx a; omega
    · funext a
      have := hx a
      simp only [embedCube_apply]
      omega

/-- Product isoperimetric inequality on a discrete `d`-cube `Q = gridCube o u` in `ℤ^d`:
`|E| · |Q \ E| ≤ u^{d+1} |∂_Q E|` for every `E ⊆ Q`. -/
theorem gridCube_card_mul_sdiff_le_edgeBoundary {d u : ℕ} (o : Site d)
    {E : Finset (Site d)} (hE : E ⊆ gridCube o u) :
    E.card * (gridCube o u \ E).card ≤
      u ^ (d + 1) * (edgeBoundary (gridCube o u) E).card := by
  let E₀ : Finset (IdxCube d u) := Finset.univ.filter fun f => embedCube o f ∈ E
  have hE_map : E₀.map (embedCube o) = E := by
    ext x
    simp only [E₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hx
      have hxQ := hE hx
      simp only [gridCube, Finset.mem_map, Finset.mem_univ, true_and] at hxQ
      rcases hxQ with ⟨f, rfl⟩
      exact ⟨f, hx, rfl⟩
  have hsdiff_map : (Finset.univ \ E₀).map (embedCube o) = gridCube o u \ E := by
    ext x
    simp only [gridCube, E₀, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, rfl⟩, hf⟩
    · rintro ⟨⟨f, rfl⟩, hnot⟩
      exact ⟨f, hnot, rfl⟩
  have hbdy_card : (idxBoundary E₀).card = (edgeBoundary (gridCube o u) E).card := by
    let pairEmb : (IdxCube d u × IdxCube d u) ↪ (Site d × Site d) :=
      ⟨fun p => (embedCube o p.1, embedCube o p.2), fun p q h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext ((embedCube o).injective h1) ((embedCube o).injective h2)⟩
    have hmap : (idxBoundary E₀).map pairEmb = edgeBoundary (gridCube o u) E := by
      ext ⟨x, y⟩
      simp only [Finset.mem_map, idxBoundary, edgeBoundary, Finset.mem_filter,
        Finset.mem_product]
      constructor
      · rintro ⟨⟨f, g⟩, ⟨⟨hf, hg⟩, hdist⟩, hxy⟩
        change (embedCube o f, embedCube o g) = (x, y) at hxy
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← hE_map]; exact Finset.mem_map_of_mem _ hf
        · rw [← hsdiff_map]; exact Finset.mem_map_of_mem _ hg
        · unfold distL1 idxDistL1 at *
          rw [← hdist]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [embedCube_apply]
          congr 1
          ring
      · rintro ⟨⟨hxE, hyS⟩, hdist⟩
        rw [← hE_map, Finset.mem_map] at hxE
        rw [← hsdiff_map, Finset.mem_map] at hyS
        rcases hxE with ⟨f, hf, rfl⟩
        rcases hyS with ⟨g, hg, rfl⟩
        refine ⟨(f, g), ⟨⟨hf, hg⟩, ?_⟩, rfl⟩
        unfold distL1 idxDistL1 at *
        rw [← hdist]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [embedCube_apply]
        congr 1
        ring
    rw [← hmap, Finset.card_map]
  have h1 : E₀.card = E.card := by rw [← hE_map, Finset.card_map]
  have h2 : (Finset.univ \ E₀).card = (gridCube o u \ E).card := by
    rw [← hsdiff_map, Finset.card_map]
  rw [← h1, ← h2, ← hbdy_card]
  exact idxCube_isoperimetry d u E₀

/-- Dimension-free minority–perimeter inequality on a discrete `d`-cube `Q = gridCube o u` (`u ≥ 1`):
`min(|E|, |Q \ E|) ≤ 2 u |∂_Q E|` for every `E ⊆ Q`. -/
theorem gridCube_min_card_sdiff_le_edgeBoundary {d u : ℕ} (hu : 1 ≤ u) (o : Site d)
    {E : Finset (Site d)} (hE : E ⊆ gridCube o u) :
    min E.card (gridCube o u \ E).card ≤
      2 * u * (edgeBoundary (gridCube o u) E).card := by
  have hprod := gridCube_card_mul_sdiff_le_edgeBoundary o hE
  have hsum : E.card + (gridCube o u \ E).card = u ^ d := by
    have h1 := Finset.card_sdiff_of_subset hE
    have h2 : E.card ≤ (gridCube o u).card := Finset.card_le_card hE
    rw [card_gridCube] at h1 h2
    omega
  have hupow : 0 < u ^ d := Nat.pow_pos (by omega)
  by_cases hle : E.card ≤ (gridCube o u \ E).card
  · rw [Nat.min_eq_left hle]
    have h2b : u ^ d ≤ 2 * (gridCube o u \ E).card := by omega
    have hmul : E.card * u ^ d ≤ u ^ d * (2 * u * (edgeBoundary (gridCube o u) E).card) := by
      calc E.card * u ^ d
          ≤ E.card * (2 * (gridCube o u \ E).card) := Nat.mul_le_mul_left _ h2b
        _ = 2 * (E.card * (gridCube o u \ E).card) := by ring
        _ ≤ 2 * (u ^ (d + 1) * (edgeBoundary (gridCube o u) E).card) :=
            Nat.mul_le_mul_left _ hprod
        _ = u ^ d * (2 * u * (edgeBoundary (gridCube o u) E).card) := by ring
    rw [Nat.mul_comm E.card] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hupow
  · have hgt : (gridCube o u \ E).card ≤ E.card := by omega
    rw [Nat.min_eq_right hgt]
    have h2a : u ^ d ≤ 2 * E.card := by omega
    have hmul : (gridCube o u \ E).card * u ^ d ≤
        u ^ d * (2 * u * (edgeBoundary (gridCube o u) E).card) := by
      calc (gridCube o u \ E).card * u ^ d
          ≤ (gridCube o u \ E).card * (2 * E.card) := Nat.mul_le_mul_left _ h2a
        _ = 2 * (E.card * (gridCube o u \ E).card) := by ring
        _ ≤ 2 * (u ^ (d + 1) * (edgeBoundary (gridCube o u) E).card) :=
            Nat.mul_le_mul_left _ hprod
        _ = u ^ d * (2 * u * (edgeBoundary (gridCube o u) E).card) := by ring
    rw [Nat.mul_comm (gridCube o u \ E).card] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hupow

end TruthMines.HigherDimAreaLaw
