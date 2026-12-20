import Mathlib.Combinatorics.SimpleGraph.Bipartite
import TruthMines.ErdosGyarfasPowerTwoCycles.CubicCodimension
import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreIncidenceRank

/-!
# A graph-facing balance obstruction

A sufficiently small nonempty branch set, all of whose vertices retain their
full degrees, cannot be balanced against its opposite side in the indicated
degree-excess inequalities.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- Surplus over degree three on a selected vertex set. -/
def shoreExcess {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset V) : ℕ := ∑ x ∈ A, (H.degree x - 3)

/-- Handshaking on a set with no vertices of degree zero or one. -/
theorem shore_degree_sum_add_count_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (hmin : ∀ x ∈ A, 2 ≤ H.degree x) :
    (∑ x ∈ A, H.degree x) + (A.filter fun x => H.degree x = 2).card =
      3 * A.card + shoreExcess H A := by
  have hconst : (3 * A.card : ℕ) = ∑ _x ∈ A, (3 : ℕ) := by simp [Nat.mul_comm]
  rw [Finset.card_filter, hconst, shoreExcess, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have h := hmin v hv
  split <;> omega

/-- A strict half-order branch side with enough incidence variables contradicts
order-minimality. When there is no high branch, all rows are subcubic owing to
the first surplus inequality, and the odd-column codimension argument applies. -/
theorem no_small_balanced_branch_set {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hno : ¬ HasPowerOfTwoCycle H) {S T : Finset V}
    (hout : ∀ v ∈ T, v ∉ S) (hsize : 2 * S.card < n) (hS : S.Nonempty)
    (hRetain : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ T) (hmin : ∀ x ∈ S, 3 ≤ H.degree x)
    (hEx : shoreExcess H T ≤ shoreExcess H S)
    (hbal : T.card + shoreExcess H T ≤ S.card + shoreExcess H S + 1) : False := by
  classical
  let N (y : ↥T) : Finset ↥S := Finset.univ.filter fun x => H.Adj x.1 y.1
  let B : Finset ↥S := Finset.univ.filter fun x => 3 < H.degree x.1
  have hxval (x : ↥S) : incidenceValence N x = H.degree x.1 := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_)
      (fun _ _ _ _ hz => Subtype.ext hz) (fun y hy => ?_)
    · simpa [N, incidenceValence] using (Finset.mem_filter.mp hy).2
    · have hxy := (H.mem_neighborFinset x.1 y).mp hy
      exact ⟨⟨y, hRetain x.1 x.2 y hxy⟩, by simp [N, hxy], rfl⟩
  have hyval (y : ↥T) : (N y).card ≤ H.degree y.1 := by
    have hh : (N y).map (Function.Embedding.subtype (· ∈ S)) ⊆ H.neighborFinset y.1 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      have hadj : H.Adj z.1 y.1 := by simpa [N] using hz
      exact (H.mem_neighborFinset y.1 z.1).mpr hadj.symm
    simpa using Finset.card_le_card hh
  have hAdj (y : ↥T) (x : ↥S) (hx : x ∈ N y) : H.Adj x.1 y.1 := by
    simpa [N] using hx
  have hSumS : shoreExcess H S = ∑ x : ↥S, (H.degree x.1 - 3) := by
    symm
    exact Finset.sum_attach S (fun x : V => H.degree x - 3)
  have hSumT : shoreExcess H T = ∑ y : ↥T, (H.degree y.1 - 3) := by
    symm
    exact Finset.sum_attach T (fun y : V => H.degree y - 3)
  by_cases hB : B.Nonempty
  · have hchoose (y : ↥T) : ∃ Q ⊆ N y, Q.card = min 3 (N y).card :=
      Finset.exists_subset_card_eq (min_le_right 3 (N y).card)
    choose Q hQN hqcard using hchoose
    have hrank := shore_incidence_rank_bound hG hno hout hsize N Q
      (fun y => (hqcard y).trans_le (min_le_left 3 _)) hAdj B hB
      (fun x _ => by change 3 ≤ incidenceValence N x; rw [hxval]; exact hmin x.1 x.2)
    have hcover : (∑ y : ↥T, ((N y) \ (Q y)).card) ≤ shoreExcess H T := by
      rw [hSumT]
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.card_sdiff_of_subset (hQN y), hqcard]
      have hd := hyval y
      omega
    have hexact : (∑ x : ↥B, (Finset.univ.filter fun y => x.1 ∈ N y).card) =
        3 * B.card + shoreExcess H S := by
      change (∑ x : ↥B, incidenceValence N x.1) = _
      simp only [hxval]
      have hs : (∑ x : ↥B, (H.degree x.1.1 - 3)) = shoreExcess H S := by
        rw [hSumS]
        calc
          _ = ∑ x ∈ B, (H.degree x.1 - 3) := Finset.sum_attach B (fun x : ↥S => H.degree x.1 - 3)
          _ = _ := Finset.sum_subset (Finset.subset_univ B) (by
            intro x _ hx
            have hle : H.degree x.1 ≤ 3 := by simpa [B] using hx
            omega)
      calc
        _ = ∑ x : ↥B, (3 + (H.degree x.1.1 - 3)) := by
          apply Finset.sum_congr rfl
          intro x _
          have hm := hmin x.1.1 x.1.2
          omega
        _ = (∑ _x : ↥B, (3 : ℕ)) + (∑ x : ↥B, (H.degree x.1.1 - 3)) :=
          Finset.sum_add_distrib
        _ = _ := by rw [hs]; simp [Nat.mul_comm]
    rw [hexact] at hrank
    have hcardB := Finset.card_le_univ B
    rw [Fintype.card_coe] at hcardB
    have hpos := Finset.card_pos.mpr hB
    omega
  · have hthree : ∀ x : ↥S, H.degree x.1 = 3 := by
      intro x
      have hd := hmin x.1 x.2
      by_contra hn
      exact hB ⟨x, by simp [B]; omega⟩
    have hex : shoreExcess H S = 0 := by simp [hSumS, hthree]
    have hext : shoreExcess H T = 0 := by omega
    have hsub (y : ↥T) : (N y).card ≤ 3 := by
      have hterm : H.degree y.1 - 3 ≤ ∑ z : ↥T, (H.degree z.1 - 3) :=
        Finset.single_le_sum (f := fun z : ↥T => H.degree z.1 - 3)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      rw [← hSumT, hext] at hterm
      have hd := hyval y
      omega
    have hg := counterexample_cubic_incidence_add_two_le_rows hG hno hout hsize N hsub hAdj hS
      (fun x => (hxval x).trans (hthree x))
    omega

/-- On the side with larger high-degree excess, at most three degree-two
vertices leave enough variables. The sole equality profile on the wrong side
has all three defects and equal excess; reorient that profile first. -/
theorem three_defect_side_arithmetic
    (a b qA qB eA eB : ℕ)
    (hqA : qA ≤ a) (hq : qA + qB ≤ 3) (hex : eB ≤ eA)
    (hOrient : eA = eB → qA ≤ 2)
    (hNontriv : 0 < qA + qB ∨ eB < eA)
    (hBal : 3 * a + eA + qB = 3 * b + eB + qA) :
    2 * (a - qA) < a + b ∧ b + eB ≤ (a - qA) + eA + 1 := by
  constructor
  · omega
  · by_cases h : eA = eB
    · have := hOrient h
      omega
    · omega

end TruthMines.ErdosGyarfasPowerTwoCycles
