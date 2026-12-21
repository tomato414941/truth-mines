module

public import TruthMines.ModularCorrelation.Defs

/-!
# An ordered family of monomials with a bound on prefix excess
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L b : ℕ} {T A : Finset (Fin L)}

/-- The part of a support preceding the cut t. -/
def part (A : Finset (Fin L)) (t : ℕ) := A.filter fun i => i.val < t

@[simp] lemma mem_part {i : Fin L} {t : ℕ} :
    i ∈ part A t ↔ i ∈ A ∧ i.val < t := by simp [part]

lemma part_mono (h : A ⊆ T) (t : ℕ) : part A t ⊆ part T t :=
  fun _ hi => mem_part.mpr ⟨h (mem_part.mp hi).1,(mem_part.mp hi).2⟩

lemma part_subset (A : Finset (Fin L)) (t : ℕ) : part A t ⊆ A :=
  filter_subset _ _

/-- The excess of ones over zeros on every prefix of T is at most b. -/
def Fair (T A : Finset (Fin L)) (b : ℕ) : Prop :=
  ∀ t : ℕ, 2 * (part A t).card ≤ (part T t).card + b

lemma part_erase (t : ℕ) {i : Fin L} (hi : i ∈ A) :
    (part (A.erase i) t).card + (if i.val < t then 1 else 0) = (part A t).card := by
  have heq : part (A.erase i) t = (part A t).erase i := by
    ext j
    simp [and_assoc]
  rw [heq]
  split
  next h =>
    have hm := mem_part.mpr ⟨hi,h⟩
    rw [card_erase_of_mem hm]
    have := card_pos.mpr ⟨i,hm⟩
    omega
  next h =>
    rw [erase_eq_of_notMem (by simp [h]),add_zero]

private lemma find_gap (hsub : A ⊆ T) (hf : Fair T A b) (hb : b < A.card) :
    ∃ i ∈ A, ∃ j ∈ T, j ∉ A ∧ j < i := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image A (fun i => i.val)
    (card_pos.mp (by omega))
  refine ⟨i,hi,?_⟩
  by_contra h
  have hA : part A (i.val+1) = A := by
    ext j
    exact mem_part.trans ⟨And.left,fun hj => ⟨hj,Nat.lt_succ_of_le (hmax j hj)⟩⟩
  have ht : part T (i.val+1) = A := by
    ext j
    rw [mem_part]
    constructor
    · rintro ⟨hj,hle⟩
      by_contra hn
      exact h ⟨j,hj,hn,Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ hle)
        fun he => hn ((Fin.ext he).symm ▸ hi))⟩
    exact fun hj => ⟨hsub hj,Nat.lt_succ_of_le (hmax j hj)⟩
  have := hf (i.val+1)
  rw [hA,ht] at this
  omega

/-- Removing an earlier zero and the first one after it cannot increase
the maximum excess. Coordinates keep their original indices. -/
lemma Fair.remove_pair (hf : Fair T A b) (hsub : A ⊆ T) (hb : b < A.card) :
    ∃ i ∈ A, ∃ j ∈ T, j ∉ A ∧ j < i ∧ Fair ((T.erase j).erase i) (A.erase i) b := by
  obtain ⟨k,hk,j,hj,hn,hjk⟩ := find_gap hsub hf hb
  obtain ⟨i,hi,hmin⟩ := exists_min_image (A.filter fun i => j < i) (fun i => i.val)
    ⟨k,mem_filter.mpr ⟨hk,hjk⟩⟩
  obtain ⟨hai,hji⟩ := mem_filter.mp hi
  refine ⟨i,hai,j,hj,hn,hji,?_⟩
  intro t
  have he := part_erase t hai
  have hjt := part_erase t hj
  have hit := part_erase t (mem_erase.mpr ⟨ne_of_gt hji,hsub hai⟩)
  have h := hf t
  by_cases h1 : i.val < t
  · simp only [ite_eq_left h1,ite_eq_left (lt_trans (Fin.lt_def.mp hji) h1)] at he hjt hit
    omega
  by_cases h2 : j.val < t
  · have ha : part A t ⊆ part A j.val := by
      intro l hl
      obtain ⟨hlA,hlt⟩ := mem_part.mp hl
      refine mem_part.mpr ⟨hlA,?_⟩
      by_contra hlj
      have hjl : j < l := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hlj))
        fun eq => hn (eq ▸ hlA)
      exact h1 (lt_of_le_of_lt (hmin l (mem_filter.mpr ⟨hlA,hjl⟩)) hlt)
    have ht : part T j.val ⊆ part ((T.erase j).erase i) t := by
      intro l hl
      obtain ⟨hlT,hlj⟩ := mem_part.mp hl
      have hlj' := Fin.lt_def.mpr hlj
      exact mem_part.mpr ⟨mem_erase.mpr ⟨ne_of_lt (lt_trans hlj' hji),
        mem_erase.mpr ⟨ne_of_lt hlj',hlT⟩⟩,lt_trans hlj h2⟩
    have := card_le_card ha
    have := card_le_card ht
    have := hf j.val
    simp only [ite_eq_right h1] at he
    omega
  simp only [ite_eq_right h1, ite_eq_right h2] at he hjt hit
  omega

end TruthMines.ModularCorrelation
