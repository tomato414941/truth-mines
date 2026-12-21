module

public import TruthMines.ModularCorrelation.Independent
public import Mathlib.Data.Nat.Find

/-!
# Room for taking unions and the change in the block score
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L M b r s D : ℕ} {A B : Finset (Fin L)}

/-- How far the support is inside both constraints. -/
def Inside (M b : ℕ) (A : Finset (Fin L)) (r : ℕ) : Prop :=
  A.card + r ≤ M ∧ ∀ t : ℕ,
    2*(part A t).card + 2*r ≤ (part (univ : Finset (Fin L)) t).card + b

def room (M b : ℕ) (A : Finset (Fin L)) : ℕ := by
  classical
  exact Nat.findGreatest (Inside M b A) M

lemma inside_zero : Inside M b A 0 ↔ A ∈ family L M b := by
  simp [Inside,mem_family,Fair]

lemma Inside.mono (h : Inside M b B r) (hab : A ⊆ B) (hs : s ≤ r) :
    Inside M b A s := by
  obtain ⟨hc,hp⟩ := h
  exact ⟨(Nat.add_le_add (card_le_card hab) hs).trans hc,fun t =>
    (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (part_mono hab t))) (Nat.mul_le_mul_left 2 hs)).trans (hp t)⟩

lemma Inside.le_room (h : Inside M b A r) : r ≤ room M b A := by
  classical
  exact Nat.le_findGreatest (Nat.le_trans (Nat.le_add_left _ _) h.1) h

lemma room_spec (h : A ∈ family L M b) : Inside M b A (room M b A) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (inside_zero.mpr h)

/-- Each added variable uses at most one unit of either margin. -/
lemma Inside.grow (h : Inside M b A r) (hb : B.card ≤ r) :
    Inside M b (A ∪ B) (r - B.card) := by
  constructor
  · have ht := card_union_le A B
    have := h.1
    omega
  intro t
  have he : part (A ∪ B) t = part A t ∪ part B t := by ext; simp; tauto
  have hdis := card_union_add_card_inter (part A t) (part B t)
  have hh := card_le_card (part_subset B t)
  have hp := h.2 t
  rw [he]
  omega

lemma room_grow (ha : A ∈ family L M b) (hb : B.card ≤ room M b A) :
    A ∪ B ∈ family L M b ∧ room M b A ≤ room M b (A ∪ B) + B.card ∧
    room M b (A ∪ B) ≤ room M b A := by
  have h := (room_spec ha).grow hb
  have hu := inside_zero.mp (h.mono (Subset.refl _) (Nat.zero_le _))
  have hl := h.le_room
  exact ⟨hu, by omega, ((room_spec hu).mono subset_union_left le_rfl).le_room⟩

lemma room_inner (hM : 4*D ≤ M) (hD : 1 ≤ D)
    (h : A ∈ family L (M - (2*D+1)) (2*D-1)) :
    A ∈ family L M (6*D+1) ∧ 2*D+1 ≤ room M (6*D+1) A := by
  obtain ⟨ha,hf⟩ := mem_family.mp h
  have hi : Inside M (6*D+1) A (2*D+1) := by
    refine ⟨by omega,?_⟩
    intro t
    have := hf t
    omega
  exact ⟨inside_zero.mp (hi.mono (Subset.refl _) (Nat.zero_le _)),hi.le_room⟩

def high (D R : ℕ) : Prop := R ≤ 2*D

instance (D R : ℕ) : Decidable (high D R) := Nat.decLe _ _

def score (D R : ℕ) := 2*R + if high D R then 2*D+1 else 0

/-- A step either uses a union inside the family or starts within
the cost of the boundary. -/
def Move (s r r' : ℕ) : Prop := r ≤ s ∨ (r ≤ r'+s ∧ r' ≤ r)

lemma Move.control {r' : ℕ} (h : Move s r r') (D : ℕ) :
    score D r + (if high D r ↔ high D r' then 0 else 2*D+1) ≤ score D r' + 2*s := by
  unfold Move at h
  unfold score high
  split_ifs <;> omega

end TruthMines.ModularCorrelation
