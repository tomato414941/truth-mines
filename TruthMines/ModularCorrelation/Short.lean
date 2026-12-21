module

public import TruthMines.ModularCorrelation.Cube

/-!
# Vanishing on a single Hamming residue class at low degree
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {I K : Type} [DecidableEq I] [Field K] {m : ℕ}

private lemma entries_zero (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    (E : Finset I) (hE : m+1 ≤ E.card) (f : I → K)
    (hz : ∀ W ⊆ E, W.card = m → ∑ i ∈ W, f i = 0) :
    ∀ i ∈ E, f i = 0 := by
  intro i hi
  have heq : ∀ j ∈ E, f j = f i := by
    intro j hj
    by_cases hij : i = j
    · rw [hij]
    have hj' : j ∈ E.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hb : m-1 ≤ ((E.erase i).erase j).card := by
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
      omega
    obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hb
    have hvi : i ∉ V := fun h => (mem_erase.mp (mem_erase.mp (hV h)).2).1 rfl
    have hvj : j ∉ V := fun h => (mem_erase.mp (hV h)).1 rfl
    have hve : V ⊆ E := hV.trans ((erase_subset _ _).trans (erase_subset _ _))
    have eqi := hz (insert i V) (insert_subset hi hve)
      (by rw [card_insert_of_notMem hvi,hv]; omega)
    have eqj := hz (insert j V) (insert_subset hj hve)
      (by rw [card_insert_of_notMem hvj,hv]; omega)
    rw [sum_insert hvi] at eqi
    rw [sum_insert hvj] at eqj
    exact add_right_cancel (eqj.trans eqi.symm)
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq (show m ≤ E.card by omega)
  have he : ∑ j ∈ W, f j = ∑ _j ∈ W, f i :=
    sum_congr rfl fun j hj => heq j (hW hj)
  rw [hz W hW hw,sum_const,hw,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hunit

/-- A single weight residue modulo m detects any nonzero coefficient
table of degree at most a on at least m(a+1) coordinates. -/
lemma small_vanishing [NeZero m] (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    {a : ℕ} {c : Finset I → K} {T : Finset I} {r : ZMod m}
    (ht : m * (a+1) ≤ T.card) (hb : BoundedOn c T a) (hz : Vanishes c T r) :
    ∀ S ⊆ T, c S = 0 := by
  induction a generalizing c T with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_one] at ht
    obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show r.val ≤ T.card from r.val_lt.le.trans ht)
    have he := hz X hX (by rw [hx,ZMod.natCast_zmod_val])
    unfold cubeEval at he
    rw [sum_eq_single_of_mem ∅ (by simp)] at he
    · intro S hS
      by_cases h : S = ∅
      · rwa [h]
      exact hb _ hS (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    · intro S hS hne
      exact hb _ ((mem_powerset.mp hS).trans hX)
        (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  | succ a ih =>
    have ht' : m*(a+1) + m ≤ T.card := by rwa [Nat.mul_succ] at ht
    have htop : ∀ U ⊆ T, U.card = a+1 → c U = 0 := by
      intro U hU hu
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
      let S := U.erase i
      have hs : S.card = a := by simp [S,card_erase_of_mem hi,hu]
      have hS : S ⊆ T := (erase_subset _ _).trans hU
      have he : m+1 ≤ (T \ S).card := by
        rw [card_sdiff_of_subset hS,hs]
        have := Nat.le_mul_of_pos_left (a+1) (show 0 < m by omega)
        omega
      suffices c (insert i S) = 0 by simpa [S,insert_erase hi] using this
      apply entries_zero hm hunit (T \ S) he (fun j => c (insert j S)) _
        i (mem_sdiff.mpr ⟨hU hi,notMem_erase _ _⟩)
      intro W hW hw
      have hwt : W ⊆ T := hW.trans sdiff_subset
      have hsw : S ⊆ T \ W := by
        intro j hj
        exact mem_sdiff.mpr ⟨hS hj,fun h => (mem_sdiff.mp (hW h)).2 hj⟩
      have hsize : m * (a+1) ≤ (T \ W).card := by
        rw [card_sdiff_of_subset hwt,hw]
        omega
      rw [← hb.top_diff hwt hsw hs]
      exact ih hsize (hb.diff hwt) (hz.diff hwt hw) S hsw
    apply ih (by omega : m * (a+1) ≤ T.card) _ hz
    intro U hU hu
    by_cases he : U.card = a+1
    · exact htop U hU he
    exact hb U hU (by omega)

end TruthMines.ModularCorrelation
