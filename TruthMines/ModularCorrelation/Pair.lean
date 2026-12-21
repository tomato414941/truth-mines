module

public import TruthMines.ModularCorrelation.Cube

/-!
# An oriented difference preserves a minimal leading term
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L m : ℕ} {K : Type} [Field K]
  {c : Finset (Fin L) → K} {T A : Finset (Fin L)} {i j : Fin L}

/-- Difference between the two opposite specializations at i and j. -/
def turn (c : Finset (Fin L) → K) (i j : Fin L) (U : Finset (Fin L)) : K :=
  c (insert i U) - c (insert j U)

def cost (S : Finset (Fin L)) := ∑ i ∈ S, i.val

lemma cost_insert {S : Finset (Fin L)} (hi : i ∉ S) :
    cost (insert i S) = i.val + cost S := sum_insert hi

structure Leading (c : Finset (Fin L) → K) (T A : Finset (Fin L)) : Prop where
  subset : A ⊆ T
  nonzero : c A ≠ 0
  bound : BoundedOn c T A.card
  minimal : ∀ B ⊆ T, B.card = A.card → c B ≠ 0 → cost A ≤ cost B

lemma Vanishes.turn {r : ZMod m} (hz : Vanishes c T r) (hi : i ∈ T) (hj : j ∈ T) :
    Vanishes (ModularCorrelation.turn c i j) ((T.erase j).erase i) (r-1) := by
  intro S hS hs
  have ht := hS.trans ((erase_subset _ _).trans (erase_subset _ _))
  have h1 : i ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  have h2 : j ∉ S := fun h => (mem_erase.mp (mem_erase.mp (hS h)).2).1 rfl
  have e1 := hz (insert i S) (insert_subset hi ht)
    (by rw [card_insert_of_notMem h1,Nat.cast_add,Nat.cast_one,hs,sub_add_cancel])
  have e2 := hz (insert j S) (insert_subset hj ht)
    (by rw [card_insert_of_notMem h2,Nat.cast_add,Nat.cast_one,hs,sub_add_cancel])
  rw [insert_eval c h1] at e1
  rw [insert_eval c h2] at e2
  unfold cubeEval ModularCorrelation.turn
  rw [sum_sub_distrib, sub_eq_zero]
  exact add_left_cancel (e1.trans e2.symm)

lemma Leading.turn (h : Leading c T A) (hi : i ∈ A) (hj : j ∈ T)
    (hn : j ∉ A) (hji : j < i) :
    Leading (ModularCorrelation.turn c i j) ((T.erase j).erase i) (A.erase i) := by
  have hei := notMem_erase i A
  have hej : j ∉ A.erase i := fun h => hn (mem_of_mem_erase h)
  have hcard := card_erase_of_mem hi
  have hcost : cost A = i.val + cost (A.erase i) := by
    simpa [insert_erase hi] using cost_insert hei
  have hij := Fin.lt_def.mp hji
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hxi,hxA⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hxi,mem_erase.mpr ⟨fun eq => hn (eq ▸ hxA),h.subset hxA⟩⟩
  · have hx : c (insert j (A.erase i)) = 0 := by
      by_contra hnz
      have hl := h.minimal (insert j (A.erase i))
        (insert_subset hj ((erase_subset _ _).trans h.subset))
        (by rw [card_insert_of_notMem hej]; have := card_pos.mpr ⟨i,hi⟩; omega) hnz
      rw [cost_insert hej] at hl
      omega
    rw [ModularCorrelation.turn,insert_erase hi,hx,sub_zero]
    exact h.nonzero
  · intro B hB hb
    have ht := hB.trans ((erase_subset _ _).trans (erase_subset _ _))
    have h1 : i ∉ B := fun h => (mem_erase.mp (hB h)).1 rfl
    have h2 : j ∉ B := fun h => (mem_erase.mp (mem_erase.mp (hB h)).2).1 rfl
    rw [ModularCorrelation.turn, h.bound _ (insert_subset (h.subset hi) ht)
      (by rw [card_insert_of_notMem h1]; omega),
      h.bound _ (insert_subset hj ht) (by rw [card_insert_of_notMem h2]; omega),sub_zero]
  · intro B hB hb hne
    have ht := hB.trans ((erase_subset _ _).trans (erase_subset _ _))
    have h1 : i ∉ B := fun h => (mem_erase.mp (hB h)).1 rfl
    have h2 : j ∉ B := fun h => (mem_erase.mp (mem_erase.mp (hB h)).2).1 rfl
    have := card_pos.mpr ⟨i,hi⟩
    by_cases hc : c (insert i B) = 0
    · have hnz : c (insert j B) ≠ 0 := fun hz => hne (by simp [ModularCorrelation.turn,hc,hz])
      have hl := h.minimal _ (insert_subset hj ht)
        (by rw [card_insert_of_notMem h2]; omega) hnz
      rw [cost_insert h2] at hl
      omega
    have hl := h.minimal _ (insert_subset (h.subset hi) ht)
      (by rw [card_insert_of_notMem h1]; omega) hc
    rw [cost_insert h1] at hl
    omega

end TruthMines.ModularCorrelation
