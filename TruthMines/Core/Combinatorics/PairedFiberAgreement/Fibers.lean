module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Core.Combinatorics.PairedFiberAgreement.Agreement

/-!
# Pairing the fibers of a finite map

A map with fibers of size at most two admits an involution exchanging each
double fiber and fixing each singleton. Count the double fibers and bound
missed fibers by the loss of image cardinality. These finite-map arguments
are independent of words and automata.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.PairedFiberAgreement

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Swap the two elements of each double fiber and fix all remaining elements. -/
lemma pair_fibers {f : Q → Q} (h : ∀ y, #{x | f x = y} ≤ 2) :
    ∃ (m : Q → Q) (B : Finset Q), Function.Involutive m ∧
      (∀ x y, f x = f y → y = x ∨ y = m x) ∧ (∀ x, m x ≠ x → f x ∈ B) ∧
      #(univ.image f) + B.card = Fintype.card Q ∧ B ⊆ univ.image f := by
  let F (y : Q) := univ.filter (fun x => f x = y)
  let R := univ.image f
  let B := R.filter fun y => (F y).card = 2
  have pair (x y : Q) (hne : y ≠ x) (hxy : f x = f y) : F (f x) = {x, y} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hne.symm]; exact h _)
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [F]
    · rw [mem_singleton.mp hz]
      simp [F, hxy]
  have haveMate (x : Q) : ∃ z, f x = f z ∧ ∀ y, f x = f y → y = x ∨ y = z := by
    by_cases hz : ∃ z, z ≠ x ∧ f x = f z
    · obtain ⟨z, hne, he⟩ := hz
      refine ⟨z, he, fun y hy => ?_⟩
      have hy' : y ∈ F (f x) := mem_filter.mpr ⟨mem_univ _, hy.symm⟩
      simpa only [pair x z hne he, mem_insert, mem_singleton] using hy'
    · exact ⟨x, rfl, fun y hy => .inl (by_contra fun hn => hz ⟨y, hn, hy⟩)⟩
  choose m hm using haveMate
  refine ⟨m, B, ?_, fun x => (hm x).2, ?_, ?_, filter_subset _ _⟩
  · intro x
    rcases (hm (m x)).2 x (hm x).1.symm with he | he
    · exact (congrArg m he.symm).trans he.symm
    · exact he.symm
  · intro x hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
    rw [pair x (m x) hx (hm x).1, card_pair hx.symm]
  · have total : ∑ y ∈ R, (F y).card = Fintype.card Q := by
      have hm' : ∀ x ∈ (univ : Finset Q), f x ∈ R :=
        fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
      simpa [F] using sum_fiberwise_of_maps_to hm' (fun _ => (1 : ℕ))
    have hsize (y : Q) (hy : y ∈ R) :
        (F y).card = 1 + (if (F y).card = 2 then 1 else 0) := by
      obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      have hlo : 0 < (F y).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
      have hhi : (F y).card ≤ 2 := h y
      split <;> omega
    rw [sum_congr rfl hsize, sum_add_distrib, sum_boole] at total
    simpa [B, R] using total

lemma missed_bound {f m : Q → Q}
    (h : ∀ y, #{x | f x = y} ≤ 2)
    (hf : ∀ x y, f x = f y → y = x ∨ y = m x) (X : Finset Q) :
    #(missed m X) ≤ 2 * (#(univ.image f) - #(X.image f)) := by
  let F (y : Q) := univ.filter fun x => f x = y
  let D := univ.image f \ X.image f
  have hs : missed m X ⊆ D.biUnion F := by
    intro x hx
    obtain ⟨hn, hm⟩ := mem_missed.mp hx
    refine mem_biUnion.mpr ⟨f x, mem_sdiff.mpr ⟨mem_image_of_mem f (mem_univ _), ?_⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    intro hmem
    obtain ⟨y, hy, he⟩ := mem_image.mp hmem
    rcases hf x y he.symm with rfl | he'
    · exact hn hy
    · exact hm (he' ▸ hy)
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  have hd : D.card = #(univ.image f) - #(X.image f) :=
    card_sdiff_of_subset (image_subset_image (subset_univ _))
  simpa [hd, mul_comm] using sum_le_card_nsmul D (fun y => (F y).card) 2 (fun y _ => h y)

end TruthMines.Core.Combinatorics.PairedFiberAgreement
