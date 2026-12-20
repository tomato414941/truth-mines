import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TruthMines.ErdosGyarfasPowerTwoCycles.CyclicShorePruning

/-!
# Order bounds for forests with few vertices of degree below three
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- A finite forest consists solely of isolated vertices, or its order plus
two is at most twice the number of vertices of degree less than three. -/
theorem acyclic_order_le_defects_or_twice_defects {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hA : H.IsAcyclic) :
    Fintype.card V ≤ degreeDefectCount H ∨ Fintype.card V + 2 ≤ 2 * degreeDefectCount H := by
  classical
  by_cases hs : H.support.Nonempty
  · right
    let S : Finset V := H.support.toFinset
    let Z : Finset V := Finset.univ.filter fun v => H.degree v = 0
    let B : Finset V := S.filter fun v => H.degree v < 3
    let K := H.induce (S : Set V)
    let : Nonempty ↥(S : Set V) := ⟨⟨hs.choose, by simp [S, hs.choose_spec]⟩⟩
    have hS (v : V) : v ∈ S ↔ 0 < H.degree v := by
      simp only [S, Set.mem_toFinset, H.degree_pos_iff_mem_support]
    have hKA : K.IsAcyclic := by
      intro v p hp
      let f := (SimpleGraph.Embedding.induce (G := H) (S : Set V)).toHom
      exact hA (p.map f) (hp.map (fun _ _ he => Subtype.ext he))
    have htop : (⊤ : SimpleGraph ↥(S : Set V)).Connected := SimpleGraph.connected_top
    obtain ⟨T, hKT, _, hTree⟩ := htop.exists_isTree_le_of_le_of_isAcyclic (le_top : K ≤ ⊤) hKA
    have hSize := hTree.card_edgeFinset
    rw [← Set.toFinset_card, Finset.toFinset_coe] at hSize
    have hEdges := Finset.card_le_card (SimpleGraph.edgeFinset_mono hKT)
    have hSum : (∑ v ∈ S, H.degree v) = 2 * K.edgeFinset.card := by
      rw [← K.sum_degrees_eq_twice_card_edges]
      have he (v : ↥(S : Set V)) : K.degree v = H.degree v.1 :=
        degree_induce_eq_full_neighbors H v (fun w hw => (hS w).mpr hw.degree_pos_right)
      simp only [he]
      exact (Finset.sum_attach S (fun v => H.degree v)).symm
    have hLower : 3 * S.card ≤ (∑ v ∈ S, H.degree v) + 2 * B.card := by
      have hconst : (3 * S.card : ℕ) = ∑ _v ∈ S, (3 : ℕ) := by simp [Nat.mul_comm]
      change 3 * S.card ≤ (∑ v ∈ S, H.degree v) + 2 * (S.filter fun v => H.degree v < 3).card
      rw [hconst, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v hv
      have hpos := (hS v).mp hv
      by_cases h : H.degree v < 3 <;> simp [h] <;> omega
    have hTotal : S.card + Z.card = Fintype.card V := by
      have he : S ∪ Z = Finset.univ := by
        ext v
        simp [Z, hS]
        omega
      have hd : Disjoint S Z := Finset.disjoint_left.mpr fun v hv hz => by
        have hh := (hS v).mp hv
        have hzero := (Finset.mem_filter.mp hz).2
        omega
      rw [← Finset.card_union_of_disjoint hd, he, Finset.card_univ]
    have hTotalD : B.card + Z.card = degreeDefectCount H := by
      have he : B ∪ Z = Finset.univ.filter fun v => H.degree v < 3 := by
        ext v
        simp [B, Z, hS]
        omega
      have hd : Disjoint B Z := Finset.disjoint_left.mpr fun v hv hz => by
        have hh := (hS v).mp (Finset.mem_filter.mp hv).1
        have hzero := (Finset.mem_filter.mp hz).2
        omega
      rw [← Finset.card_union_of_disjoint hd, he, degreeDefectCount]
    omega
  · left
    have hz (v : V) : H.degree v = 0 := by
      by_contra h
      exact hs ⟨v, (H.degree_pos_iff_mem_support v).mp (Nat.pos_of_ne_zero h)⟩
    simp [degreeDefectCount, hz]

/-- Numerical form of the three-defect obstruction. A bipartite shore with
at most t = 1, 2, or 3 affected vertices has order at most 1, 2, or 4,
respectively, without a maximum-degree assumption. -/
theorem vertex_minimum_bipartite_shore_small_order {n t : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hno : ¬ HasPowerOfTwoCycle H)
    (ht : t ≤ 3) (hq : degreeDefectCount H ≤ t) (c : V → Bool)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) :
    Fintype.card V ≤ t ∨ Fintype.card V + 2 ≤ 2 * t := by
  have hA : H.IsAcyclic := by
    intro v p
    exact vertex_minimum_excludes_cyclic_bipartite_shore_three_defects hG hcard hno
      (hq.trans ht) c hc v p
  rcases acyclic_order_le_defects_or_twice_defects H hA with h | h
  · exact Or.inl (h.trans hq)
  · exact Or.inr (by omega)

end TruthMines.ErdosGyarfasPowerTwoCycles
