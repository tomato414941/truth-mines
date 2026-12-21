module

public import TruthMines.ModularCorrelation.Walk
public import Mathlib.Data.Nat.Find

/-!
# Reflection of the first prefix with excess b + 1
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L b t u : ℕ} {A : Finset (Fin L)}

/-- Complement on the prefix and leave the suffix unchanged. -/
def flipPart (A : Finset (Fin L)) (t : ℕ) : Finset (Fin L) :=
  (part univ t \ A) ∪ (A \ part univ t)

@[simp] lemma flipPart_twice (A : Finset (Fin L)) (t : ℕ) :
    flipPart (flipPart A t) t = A := by
  ext i
  simp [flipPart]
  grind

lemma part_flipPart (A : Finset (Fin L)) (htu : u ≤ t) :
    part (flipPart A t) u = part univ u \ part A u := by
  ext i
  simp [flipPart]
  grind

def Crosses (A : Finset (Fin L)) (b t : ℕ) : Prop :=
  (part (univ : Finset (Fin L)) t).card + b < 2*(part A t).card

def firstCut (A : Finset (Fin L)) (b : ℕ) (h : ¬Fair univ A b) : ℕ := by
  classical
  exact Nat.find (show ∃ t, Crosses A b t by simpa [Crosses,Fair, not_forall] using h)

lemma cut_spec (h : ¬Fair univ A b) :
    Crosses A b (firstCut A b h) ∧ ∀ v < firstCut A b h, ¬Crosses A b v := by
  classical
  unfold firstCut
  exact ⟨Nat.find_spec _, fun _ hv => Nat.find_min _ hv⟩

lemma flipPart_card (h : ¬Fair univ A b) :
    (flipPart A (firstCut A b h)).card + (b+1) ≤ A.card := by
  let t := firstCut A b h
  have hx : Crosses A b t := (cut_spec h).1
  unfold Crosses at hx
  have he : part (univ : Finset (Fin L)) t \ A = part univ t \ part A t := by
    ext i; simp; grind
  have he' : A \ part univ t = A \ part A t := by ext i; simp; grind
  have hd : Disjoint (part univ t \ A) (A \ part univ t) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  change (flipPart A t).card + (b+1) ≤ A.card
  rw [flipPart,card_union_of_disjoint hd,he,he',
    card_sdiff_of_subset (part_mono (subset_univ A) t),card_sdiff_of_subset (part_subset A t)]
  have := card_le_card (part_mono (subset_univ A) t)
  have := card_le_card (part_subset A t)
  omega

private lemma cut_le {B : Finset (Fin L)} (ha : ¬Fair univ A b) (hb : ¬Fair univ B b)
    (he : flipPart A (firstCut A b ha) = flipPart B (firstCut B b hb)) :
    firstCut A b ha ≤ firstCut B b hb := by
  by_contra! h
  have hne := (cut_spec ha).2 _ h
  have hyes := (cut_spec hb).1
  have e := congrArg (fun Z => (part Z (firstCut B b hb)).card) he
  rw [part_flipPart A h.le,part_flipPart B le_rfl,
    card_sdiff_of_subset (part_mono (subset_univ A) _),
    card_sdiff_of_subset (part_mono (subset_univ B) _)] at e
  have := card_le_card (part_mono (subset_univ A) (firstCut B b hb))
  have := card_le_card (part_mono (subset_univ B) (firstCut B b hb))
  unfold Crosses at hne hyes
  omega

lemma flipPart_injective {B : Finset (Fin L)} (ha : ¬Fair univ A b) (hb : ¬Fair univ B b)
    (he : flipPart A (firstCut A b ha) = flipPart B (firstCut B b hb)) : A = B := by
  have hx := le_antisymm (cut_le ha hb he) (cut_le hb ha he.symm)
  rw [hx] at he
  simpa using congrArg (fun Z => flipPart Z (firstCut B b hb)) he

end TruthMines.ModularCorrelation
