module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card

/-! # Separating nearby binary words using few colors -/

@[expose] public section

open Finset

namespace TruthMines.Green25

abbrev Word (d : ℕ) := Fin d → Bool

def diff {d : ℕ} (x y : Word d) := univ.filter fun i => x i ≠ y i

private theorem list_diff {d h : ℕ} (S : Finset (Fin d)) (hs : S.card ≤ h) :
    ∃ w : Fin h → Option (Fin d), ∀ i, (∃ j, w j = some i) ↔ i ∈ S := by
  let e := Fintype.equivFin ↥S
  have hc : Fintype.card ↥S ≤ h := by simpa using hs
  refine ⟨fun j => if hj : j.val < Fintype.card ↥S then
    some (e.symm ⟨j.val, hj⟩).val else none, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj⟩
    dsimp only at hj
    split at hj
    · rw [← Option.some.inj hj]
      exact Subtype.property _
    · contradiction
  · intro hi
    let j := e ⟨i, hi⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hc⟩, ?_⟩
    dsimp only
    rw [dite_eq_left j.isLt]
    simp [j]

private theorem ball_bound {d h : ℕ} (x : Word d) (S : Finset (Word d)) :
    (S.filter fun y => (diff x y).card ≤ h).card ≤ (d + 1)^h := by
  classical
  let flip := fun (w : Fin h → Option (Fin d)) (i : Fin d) =>
    if ∃ j, w j = some i then !(x i) else x i
  have hs : (S.filter fun y => (diff x y).card ≤ h) ⊆ univ.image flip := by
    intro y hy
    obtain ⟨w, hw⟩ := list_diff (diff x y) (mem_filter.mp hy).2
    refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
    funext i
    simp only [flip, hw, diff, mem_filter, mem_univ, true_and]
    cases x i <;> cases y i <;> decide
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simp

/-- Words with the same label are identical or differ in more than h bits. -/
theorem hamming_labels (d h : ℕ) :
    ∃ c : Word d → Fin ((d + 1)^h + 1),
      ∀ x y, c x = c y → x ≠ y → h < (diff x y).card := by
  classical
  suffices ∀ S : Finset (Word d), ∃ c : Word d → Fin ((d + 1)^h + 1),
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≠ y → h < (diff x y).card by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hc⟩ := ih
    let B := S.filter fun y => (diff a y).card ≤ h
    have hu : (B.image c).card < (univ : Finset (Fin ((d + 1)^h + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (ball_bound a S))
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hu
    have sep (y) (hy : y ∈ S) (he : b = c y) : h < (diff a y).card := by
      by_contra! hle
      exact hb (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hle⟩, he.symm⟩)
    refine ⟨Function.update c a b, ?_⟩
    intro x hx y hy he hn
    rcases mem_insert.mp hx with rfl | hx₀ <;> rcases mem_insert.mp hy with rfl | hy₀
    · contradiction
    · rw [Function.update_self, Function.update_of_ne hn.symm] at he
      exact sep y hy₀ he
    · rw [Function.update_self, Function.update_of_ne hn] at he
      simpa only [diff, ne_comm] using sep x hx₀ he.symm
    · rw [Function.update_of_ne (show x ≠ a by rintro rfl; contradiction),
        Function.update_of_ne (show y ≠ a by rintro rfl; contradiction)] at he
      exact hc x hx₀ y hy₀ he hn

end TruthMines.Green25
