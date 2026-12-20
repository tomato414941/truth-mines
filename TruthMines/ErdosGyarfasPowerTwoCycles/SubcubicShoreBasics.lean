import TruthMines.ErdosGyarfasPowerTwoCycles.BipartiteShoreTarget
import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreForestOrder

/-! Deficit and order bookkeeping for the subcubic descent. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- The number of vertices below degree three is at most the total deficit. -/
theorem degreeDefectCount_le_subcubicDeficit {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : degreeDefectCount H ≤ subcubicDeficit H := by
  classical
  rw [degreeDefectCount, Finset.card_filter, subcubicDeficit]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : H.degree v < 3
  · rw [ite_eq_left h]
    omega
  · simp [h]

/-- For a subcubic vertex set of minimum degree two, one pays exactly one
unit for every degree-two vertex. -/
theorem subcubic_deficit_on_set_eq_degree_two_count {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (hlo : ∀ v ∈ A, 2 ≤ H.degree v) (hhi : ∀ v ∈ A, H.degree v ≤ 3) :
    (∑ v ∈ A, (3 - H.degree v)) = (A.filter fun v => H.degree v = 2).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v hv
  have hl := hlo v hv
  have hh := hhi v hv
  split <;> omega

/-- Pruning an isolated vertex or leaf decreases the total deficit by at
least one, so the one-sided condition at the upper endpoint is not needed
after a pruning step. -/
theorem subcubicDeficit_induce_erase_low_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hx : H.degree x ≤ 1) :
    subcubicDeficit (H.induce ((Finset.univ.erase x : Finset V) : Set V)) <
      subcubicDeficit H := by
  classical
  let S : Finset V := Finset.univ.erase x
  let K := H.induce (S : Set V)
  have hneigh : (∑ z ∈ S, if H.Adj z x then (1 : ℕ) else 0) ≤ H.degree x := by
    rw [Finset.sum_boole, ← H.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro z hz
    exact (H.mem_neighborFinset x z).mpr (Finset.mem_filter.mp hz).2.symm
  have hsum := Finset.sum_insert (f := fun v : V => 3 - H.degree v)
    (Finset.notMem_erase x (Finset.univ : Finset V))
  change (∑ v ∈ insert x S, (3 - H.degree v)) =
    (3 - H.degree x) + ∑ v ∈ S, (3 - H.degree v) at hsum
  have hInsert : insert x S = Finset.univ := Finset.insert_erase (Finset.mem_univ x)
  rw [hInsert] at hsum
  have hBound : subcubicDeficit K ≤ ∑ z ∈ S, ((3 - H.degree z) + if H.Adj z x then 1 else 0) := by
    change (∑ z : ↥(S : Set V), (3 - K.degree z)) ≤ _
    rw [← Finset.sum_attach S (fun z => (3 - H.degree z) + if H.Adj z x then 1 else 0)]
    apply Finset.sum_le_sum
    intro z _
    have he : K.degree z + (if H.Adj z.1 x then 1 else 0) = H.degree z.1 :=
      degree_induce_erase_one H x z
    by_cases h : H.Adj z.1 x
    · rw [ite_eq_left h] at he ⊢
      omega
    · rw [ite_eq_right h] at he ⊢
      omega
  rw [Finset.sum_add_distrib] at hBound
  change subcubicDeficit K < ∑ v, (3 - H.degree v)
  omega

/-- The edge bound for a nonempty forest, by extending it to a spanning
tree of the complete graph. -/
theorem acyclic_edges_add_one_le_card {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hA : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  have htop : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨T, hHT, _, ht⟩ := htop.exists_isTree_le_of_le_of_isAcyclic (le_top : H ≤ ⊤) hA
  have hm := Finset.card_le_card (SimpleGraph.edgeFinset_mono hHT)
  have hc := ht.card_edgeFinset
  omega

/-- A subcubic graph with an edge and total deficit below the forest
edge lower bound contains a cycle. -/
theorem subcubic_has_cycle_of_deficit_lt_edges_add_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHi : ∀ v, H.degree v ≤ 3)
    (hDef : subcubicDeficit H < H.edgeFinset.card + 3) (hEdge : ∃ a b, H.Adj a b) :
    ∃ (v : V) (p : H.Walk v v), p.IsCycle := by
  classical
  by_contra! ha
  obtain ⟨a, _, _⟩ := hEdge
  let : Nonempty V := ⟨a⟩
  have hEdgeBound := acyclic_edges_add_one_le_card H (by intro v p; exact ha v p)
  have hdeg : (∑ v, H.degree v) + subcubicDeficit H = 3 * Fintype.card V := by
    rw [subcubicDeficit, ← Finset.sum_add_distrib, ← Finset.card_univ]
    calc
      _ = ∑ _v : V, (3 : ℕ) := Finset.sum_congr rfl (fun v _ => by have h := hHi v; omega)
      _ = _ := by simp [Nat.mul_comm]
  rw [H.sum_degrees_eq_twice_card_edges] at hdeg
  omega

/-- Three or fewer total deficits cannot occur in a subcubic forest
containing an edge. -/
theorem subcubic_has_cycle_of_edge_and_deficit_le_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHi : ∀ v, H.degree v ≤ 3)
    (hDef : subcubicDeficit H ≤ 3) (hEdge : ∃ a b, H.Adj a b) :
    ∃ (v : V) (p : H.Walk v v), p.IsCycle := by
  classical
  by_contra! ha
  obtain ⟨a, b, hab⟩ := hEdge
  let : Nonempty V := ⟨a⟩
  have hEdgeBound := acyclic_edges_add_one_le_card H (by intro v p; exact ha v p)
  have hv := H.degree_lt_card_verts a
  have hp := hab.degree_pos_left
  have hdeg : (∑ v, H.degree v) + subcubicDeficit H = 3 * Fintype.card V := by
    rw [subcubicDeficit, ← Finset.sum_add_distrib, ← Finset.card_univ]
    calc
      _ = ∑ _v : V, (3 : ℕ) := Finset.sum_congr rfl (fun v _ => by have h := hHi v; omega)
      _ = _ := by simp [Nat.mul_comm]
  rw [H.sum_degrees_eq_twice_card_edges] at hdeg
  omega

/-- A finite nonempty graph of minimum degree two contains a cycle. -/
theorem has_cycle_of_min_degree_two {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : ∀ v, 2 ≤ H.degree v) :
    ∃ (v : V) (p : H.Walk v v), p.IsCycle := by
  classical
  by_contra! ha
  have hEdgeBound := acyclic_edges_add_one_le_card H (by intro v p; exact ha v p)
  have hdeg : 2 * Fintype.card V ≤ ∑ v, H.degree v := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  rw [H.sum_degrees_eq_twice_card_edges] at hdeg
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
