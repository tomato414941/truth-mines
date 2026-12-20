import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryIncidenceCompression

/-! Deficit accounting for deletion of one of the three boundary colours. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- Two distinct colours remain at a cubic centre after deleting one colour. -/
theorem retained_count_of_three_colours {B : Type*} (N : Finset B) (c : B → Fin 3)
    (hcard : N.card = 3) (hr : ∀ i, ∃! y, y ∈ N ∧ c y = i) (i : Fin 3) :
    (N.filter fun y => c y ≠ i).card = 2 := by
  have hx : (N.filter fun y => c y = i).card = 1 :=
    Finset.card_eq_one_iff_existsUnique.mpr (by simpa only [Finset.mem_filter] using hr i)
  have hy : (N.filter fun y => c y = i).card + (N.filter fun y => c y ≠ i).card = N.card := by
    exact Finset.card_filter_add_card_filter_not (s := N) (p := fun y => c y = i)
  omega

/-- A two-entry column of two distinct colours loses at most one entry. It
loses one exactly when it contains the deleted colour. -/
theorem retained_count_of_two_colours {B : Type*} (N : Finset B) (c : B → Fin 3)
    (hcard : N.card = 2) (hinj : Set.InjOn c ↑N) (i : Fin 3) :
    (N.filter fun y => c y ≠ i).card = if i ∈ N.image c then 1 else 2 := by
  have hx : (N.filter fun y => c y = i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun y hy z hz => ?_
    rcases Finset.mem_filter.mp hy with ⟨hyN, hyc⟩
    rcases Finset.mem_filter.mp hz with ⟨hzN, hzc⟩
    exact hinj hyN hzN (hyc.trans hzc.symm)
  have hy : (N.filter fun y => c y = i).card + (N.filter fun y => c y ≠ i).card = N.card := by
    exact Finset.card_filter_add_card_filter_not (s := N) (p := fun y => c y = i)
  by_cases hi : i ∈ N.image c
  · obtain ⟨y, hyN, hcy⟩ := Finset.mem_image.mp hi
    have hpos : 0 < (N.filter fun y => c y = i).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyN, hcy⟩⟩
    simp only [ite_eq_left hi]
    omega
  · have hz : (N.filter fun y => c y = i).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hi (Finset.mem_image.mpr ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩)
    simp only [ite_eq_right hi]
    omega

/-- After discarding rows and then discarding some columns, the total deficit
of the retained rows is the intrinsic retained deficit plus the number of
incidences lost at the discarded columns. -/
theorem sum_compression_deficit_eq {B X : Type*} [Fintype X] [DecidableEq B] [DecidableEq X]
    (P : B → Finset X) (K : Finset B) (usable : X → Prop) [DecidablePred usable]
    (hg : ∀ y ∈ K, (P y).card = 2 ∨ (P y).card = 3) :
    (∑ y ∈ K, (3 - ((P y).filter usable).card)) =
      (K.filter fun y => (P y).card = 2).card +
      (∑ x : X, if usable x then 0 else (K.filter fun y => x ∈ P y).card) := by
  classical
  have hp (y : B) (hy : y ∈ K) :
      (3 - ((P y).filter usable).card) =
        (if (P y).card = 2 then 1 else 0) + ((P y).filter fun x => ¬ usable x).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := P y) (p := usable)
    rcases hg y hy with hc | hc <;> simp [hc] <;> omega
  have hcalc :
      (∑ y ∈ K, ((P y).filter fun x => ¬ usable x).card) =
        (∑ x : X, if usable x then 0 else (K.filter fun y => x ∈ P y).card) := by
    simp only [Finset.card_filter]
    have he (y : B) :
        (∑ x ∈ P y, if ¬ usable x then 1 else 0 : ℕ) =
          ∑ x : X, if usable x then 0 else if x ∈ P y then 1 else 0 := by
      have heq : (Finset.univ.filter (fun x => x ∈ P y)) = P y := by ext; simp
      rw [← heq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : usable x <;> by_cases hxy : x ∈ P y <;> simp [hx, hxy]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : usable x <;> simp [hx]
  calc
    _ = ∑ y ∈ K, ((if (P y).card = 2 then 1 else 0) + ((P y).filter fun x => ¬ usable x).card) :=
      Finset.sum_congr rfl hp
    _ = _ := by simp only [Finset.sum_add_distrib, hcalc, Finset.sum_boole, Nat.cast_id]

end TruthMines.ErdosGyarfasPowerTwoCycles
