import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreStarRemoval
import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreForestOrder

/-! Bipartite shores separated by at most three shared vertices, with no degree ceiling. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- The number of deficient vertices is bounded by their summed positive
degree deficit, even when other vertices have high degree. -/
theorem degree_defect_count_le_total {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    degreeDefectCount H ≤ subcubicDeficit H := by
  classical
  rw [degreeDefectCount, Finset.card_filter, subcubicDeficit]
  exact Finset.sum_le_sum fun v _ => by
    split <;> omega

/-- A nonempty forest has positive degree deficit at least its order plus two,
with no cap on its degrees. -/
theorem acyclic_card_add_two_le_total_deficit {V : Type u} [Fintype V]
    [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj] (hA : H.IsAcyclic) :
    Fintype.card V + 2 ≤ subcubicDeficit H := by
  have hE := acyclic_edges_add_one_le_card H hA
  have hsum : 3 * Fintype.card V ≤ (∑ v, H.degree v) + subcubicDeficit H := by
    rw [subcubicDeficit, ← Finset.sum_add_distrib]
    calc
      3 * Fintype.card V = ∑ _v : V, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => by omega
  rw [H.sum_degrees_eq_twice_card_edges] at hsum
  omega

private theorem degIn_le_degree {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) (v : V) :
    degIn H D v ≤ H.degree v := by
  have he := degIn_complement_add_inside H D v
  omega

/-- Drop the interface vertices with at most one retained incidence. Each
kept interface contributes at most one initial deficit, and each dropped
interface costs at most one more, regardless of the other vertices' degrees. -/
theorem thin_interface_positive_deficit {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V)
    (hInt : ∀ v ∉ T, 3 ≤ H.degree v) :
    let D := T.filter fun v => H.degree v ≤ 1
    let S : Finset V := Finset.univ \ D
    subcubicDeficit (H.induce (S : Set V)) ≤ T.card := by
  classical
  intro D S
  let J := H.induce (S : Set V)
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hInit : (∑ v ∈ S, (3 - H.degree v)) ≤ (T \ D).card := by
    calc
      _ ≤ ∑ v ∈ S, if v ∈ T then (1 : ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases hvT : v ∈ T
        · have hvD := (Finset.mem_sdiff.mp hv).2
          have hd : ¬ H.degree v ≤ 1 :=
            fun h => hvD (Finset.mem_filter.mpr ⟨hvT, h⟩)
          simp only [hvT, ite_true]
          omega
        · have hd := hInt v hvT
          simp only [hvT, ite_false]
          omega
      _ = (T \ D).card := by
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [S, and_comm]
  have hCross : (∑ v ∈ S, degIn H D v) = ∑ v ∈ D, degIn H S v := by
    simp only [degIn, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : H.Adj v u
    · simp [h, h.symm]
    · have hn : ¬ H.Adj u v := fun hh => h hh.symm
      simp [h, hn]
  have hDcard : (∑ v ∈ D, degIn H S v) ≤ D.card := by
    calc
      _ ≤ ∑ _v ∈ D, (1 : ℕ) := Finset.sum_le_sum fun v hv =>
        (degIn_le_degree H S v).trans (Finset.mem_filter.mp hv).2
      _ = _ := by simp
  have hJ :
      subcubicDeficit J ≤ (∑ v ∈ S, (3 - H.degree v)) + ∑ v ∈ S, degIn H D v := by
    change (∑ x : ↥(S : Set V), (3 - J.degree x)) ≤ _
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach S (fun v => (3 - H.degree v) + degIn H D v)]
    apply Finset.sum_le_sum
    intro x _
    have he := degree_induce_complement_add_inside H D x
    change J.degree x + degIn H D x.1 = H.degree x.1 at he
    omega
  change subcubicDeficit J ≤ T.card
  rw [hCross] at hJ
  have hcard := Finset.card_sdiff_of_subset hDT
  have hle := Finset.card_le_card hDT
  omega

/-- An auxiliary bipartite shore with no more than three interface
vertices and many ordinary vertices cannot occur at or below the
unrestricted minimum counterexample's order. All ordinary vertices
must have their degree at least three already inside the shore. -/
theorem vertex_minimum_excludes_bipartite_thin_interface {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : Fintype.card V ≤ n) (hNo : ¬ HasPowerOfTwoCycle H)
    (c : V → Bool) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (T : Finset V) (hT : T.card ≤ 3) (hInt : ∀ v ∉ T, 3 ≤ H.degree v)
    (hNonempty : (Finset.univ \ T : Finset V).Nonempty)
    (hLarge : T.card < (Finset.univ \ T : Finset V).card + 2) : False := by
  classical
  let D := T.filter fun v => H.degree v ≤ 1
  let S : Finset V := Finset.univ \ D
  let J := H.induce (S : Set V)
  have hS : (Finset.univ \ T : Finset V) ⊆ S :=
    Finset.sdiff_subset_sdiff (by rfl) (Finset.filter_subset _ _)
  have hcardS : Fintype.card ↥(S : Set V) = S.card := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  let _ : Nonempty ↥(S : Set V) := ⟨⟨hNonempty.choose, hS hNonempty.choose_spec⟩⟩
  have hD : subcubicDeficit J ≤ T.card := thin_interface_positive_deficit H T hInt
  have hDef : degreeDefectCount J ≤ 3 :=
    (degree_defect_count_le_total J).trans (hD.trans hT)
  have hOrd : Fintype.card ↥(S : Set V) ≤ n := by
    rw [hcardS]
    exact (Finset.card_le_univ S).trans hOrder
  have hA : J.IsAcyclic := by
    intro v p
    exact vertex_minimum_excludes_cyclic_bipartite_shore_three_defects hG hOrd
      (no_powerOfTwoCycle_induce hNo) hDef (fun z => c z.1) (fun x y h => hc x.1 y.1 h) v p
  have hForest := acyclic_card_add_two_le_total_deficit J hA
  have hS' := Finset.card_le_card hS
  rw [hcardS] at hForest
  omega

/-- With at most three crossing edges a bipartite shore of a minimum
counterexample is a tree shore, and its order plus two is at most the
number of crossing edges. This excludes nontrivial cuts of size at
most three when the entire graph is bipartite off one vertex. -/
theorem vertex_minimum_bipartite_three_edge_cut_order {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (D : Finset (Fin n))
    (hS : (Finset.univ \ D : Finset (Fin n)).Nonempty)
    (c : ↥((Finset.univ \ D : Finset (Fin n)) : Set (Fin n)) → Bool)
    (hc : ∀ x y, G.Adj x.1 y.1 → c x ≠ c y)
    (hCut : (∑ v ∈ D, degIn G (Finset.univ \ D) v) ≤ 3) :
    (Finset.univ \ D : Finset (Fin n)).card + 2 ≤
      ∑ v ∈ D, degIn G (Finset.univ \ D) v := by
  classical
  let S : Finset (Fin n) := Finset.univ \ D
  let J := G.induce (S : Set (Fin n))
  let _ : Nonempty ↥(S : Set (Fin n)) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hSCard : Fintype.card ↥(S : Set (Fin n)) = S.card := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hC : (∑ v ∈ S, degIn G D v) = ∑ v ∈ D, degIn G S v := by
    simp only [degIn, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : G.Adj b a
    · simp [h, h.symm]
    · have h' : ¬ G.Adj a b := fun he => h he.symm
      simp [h, h']
  have hPos : subcubicDeficit J ≤ ∑ v ∈ D, degIn G S v := by
    rw [← hC]
    change (∑ x : ↥(S : Set (Fin n)), (3 - J.degree x)) ≤ _
    rw [← Finset.sum_attach S (fun v => degIn G D v)]
    apply Finset.sum_le_sum
    intro x _
    have he := degree_induce_complement_add_inside G D x
    change J.degree x + degIn G D x.1 = G.degree x.1 at he
    have hv := hG.1.2.1 x.1
    omega
  have hOrder : Fintype.card ↥(S : Set (Fin n)) ≤ n := by
    rw [hSCard]
    simpa using Finset.card_le_univ S
  have hA : J.IsAcyclic := by
    intro v p
    exact vertex_minimum_excludes_cyclic_bipartite_shore_three_defects hG hOrder
      (no_powerOfTwoCycle_induce hG.1.2.2) ((degree_defect_count_le_total J).trans
        (hPos.trans hCut)) c hc v p
  have hDef := (acyclic_card_add_two_le_total_deficit J hA).trans hPos
  rw [hSCard] at hDef
  exact hDef

end TruthMines.ErdosGyarfasPowerTwoCycles
