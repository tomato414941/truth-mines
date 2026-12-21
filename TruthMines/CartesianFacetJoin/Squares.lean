module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

set_option autoImplicit false

@[expose] public section

namespace TruthMines.CartesianJoin

variable {X A B : Type*} [DecidableEq X]

private theorem diagonal_common_in {U V W : Finset X} {n : ℕ}
    (hW : W.card = n) (hU : (U ∩ W).card = n - 1)
    (hV : (V ∩ W).card = n - 1) (hUV : (U ∩ V).card ≤ n - 2) :
    U ∩ V ⊆ W := by
  let P := U ∩ W
  let Q := V ∩ W
  have hPU : P ⊆ U := Finset.inter_subset_left
  have hQV : Q ⊆ V := Finset.inter_subset_left
  have hPQ : P ∩ Q ⊆ U ∩ V := Finset.inter_subset_inter hPU hQV
  have hUnion : P ∪ Q ⊆ W := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hn := Finset.card_le_card hUnion
  have hc := Finset.card_union_add_card_inter P Q
  have hp : P.card = n-1 := hU
  have hq : Q.card = n-1 := hV
  have hEq : P ∩ Q = U ∩ V := Finset.eq_of_subset_of_card_le hPQ (by omega)
  rw [← hEq]
  exact Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_right

/-- In a chordless square of equal-sized facets, opposite ridge moves
omit the same vertex label. -/
theorem square_parallel_omission {P Q R S : Finset X} {n : ℕ}
    (hP : P.card = n) (hR : R.card = n)
    (hPQ : (P ∩ Q).card = n - 1) (hPR : (P ∩ R).card = n - 1)
    (hQS : (Q ∩ S).card = n - 1) (hRS : (R ∩ S).card = n - 1)
    (hPS : (P ∩ S).card ≤ n - 2) (hQR : (Q ∩ R).card ≤ n - 2)
    (hQ : Q.card = n) (hS : S.card = n) (hn : 2 ≤ n) :
    P \ Q = R \ S := by
  have hA : Q ∩ R ⊆ P := diagonal_common_in hP
    (by simpa only [Finset.inter_comm Q P] using hPQ)
    (by simpa only [Finset.inter_comm R P] using hPR) hQR
  have hB : Q ∩ R ⊆ S := diagonal_common_in hS hQS hRS hQR
  have hC : P ∩ S ⊆ Q := diagonal_common_in hQ hPQ
    (by simpa only [Finset.inter_comm S Q] using hQS) hPS
  have hD : P ∩ S ⊆ R := diagonal_common_in hR hPR
    (by simpa only [Finset.inter_comm S R] using hRS) hPS
  have hDiag : P ∩ S = Q ∩ R := Finset.eq_of_subset_of_card_le
    (Finset.subset_inter hC hD) (Finset.card_le_card (Finset.subset_inter hA hB))
  have hcPQ : (P \ Q).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm Q P,hPQ]; omega
  have hcPR : (P \ R).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm R P,hPR]; omega
  have hcRS : (R \ S).card = 1 := by rw [Finset.card_sdiff,hR,Finset.inter_comm S R,hRS]; omega
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcPQ,hcRS])
  intro x hx
  have hp := Finset.mem_sdiff.mp hx
  have hxr : x ∈ R := by
    by_contra h
    have hx' : x ∈ P \ R := Finset.mem_sdiff.mpr ⟨hp.1,h⟩
    have heQ : P \ Q = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by simp [hcPQ])
    have heR : P \ R = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx') (by simp [hcPR])
    have hsub : P.erase x ⊆ Q ∩ R := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · by_contra hq
        have hh := Finset.mem_sdiff.mpr ⟨hy,hq⟩
        simp [heQ,hne] at hh
      · by_contra hr
        have hh := Finset.mem_sdiff.mpr ⟨hy,hr⟩
        simp [heR,hne] at hh
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp.1,hP] at hcard
    omega
  refine Finset.mem_sdiff.mpr ⟨hxr,?_⟩
  intro hxs
  apply hp.2
  have hh : x ∈ P ∩ S := Finset.mem_inter.mpr ⟨hp.1,hxs⟩
  rw [hDiag] at hh
  exact (Finset.mem_inter.mp hh).1

/-- Product adjacency on the coordinate set of facets. -/
def productAdj (G : SimpleGraph A) (H : SimpleGraph B) (u v : A × B) : Prop :=
  (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ H.Adj u.2 v.2)

end TruthMines.CartesianJoin
