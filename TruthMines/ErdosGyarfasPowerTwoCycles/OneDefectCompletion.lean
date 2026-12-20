import Mathlib.Combinatorics.SimpleGraph.Sum
import TruthMines.ErdosGyarfasPowerTwoCycles.SubdivisionReductions

/-! A bridge between two copies repairs one degree defect without creating a new cycle. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped Sym2

private def foldSum {V : Type*} (K : SimpleGraph V) : K.sum K →g K where
  toFun := Sum.elim id id
  map_rel' {a b} h := by cases a <;> cases b <;> first | exact h | simp at h

private lemma same_side_of_mem_support {V : Type*} {K : SimpleGraph V} {u v : V ⊕ V}
    (p : (K.sum K).Walk u v) {z : V ⊕ V} (hz : z ∈ p.support) :
    u.isLeft = z.isLeft := by
  classical
  have hr : (K.sum K).Reachable u z := ⟨p.takeUntil z hz⟩
  cases u with
  | inl u =>
    cases z with
    | inl z => rfl
    | inr z => exact False.elim (SimpleGraph.not_reachable_sum_inl_inr u z hr)
  | inr u =>
    cases z with
    | inl z => exact False.elim (SimpleGraph.not_reachable_sum_inl_inr z u hr.symm)
    | inr z => rfl

/-- Joining the two copies of the root by a bridge does not add power-of-two cycles. -/
theorem no_powerOfTwoCycle_bridge_double {V : Type*} {K : SimpleGraph V} (x : V)
    (hK : ¬ HasPowerOfTwoCycle K) :
    ¬ HasPowerOfTwoCycle (K.sum K ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inr x)) := by
  classical
  let Q := K.sum K ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inr x)
  have hb : Q.IsBridge s(Sum.inl x, Sum.inr x) :=
    SimpleGraph.isBridge_sup_edge.mpr
      (SimpleGraph.IsBridge.of_not_reachable (SimpleGraph.not_reachable_sum_inl_inr x x))
  rintro ⟨u, w, k, hw, hk, hlen⟩
  have he : ∀ e ∈ w.edges, e ∈ (K.sum K).edgeSet := by
    intro e hem
    have hh := w.edges_subset_edgeSet hem
    rw [SimpleGraph.edgeSet_sup] at hh
    rcases hh with h | h
    · exact h
    · have heq : e = s(Sum.inl x, Sum.inr x) := by
        unfold SimpleGraph.edge at h
        rw [SimpleGraph.edgeSet_fromEdgeSet] at h
        exact h.1
      exact (hb.notMem_edges_of_isCycle hw (heq ▸ hem)).elim
  let w' := w.transfer (K.sum K) he
  let w'' := w'.map (foldSum K)
  have hlen' : w''.length = 2 ^ k := by
    change (w'.map (foldSum K)).length = 2 ^ k
    rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer, hlen]
  have hnd : w''.support.tail.Nodup := by
    change (w'.map (foldSum K)).support.tail.Nodup
    rw [SimpleGraph.Walk.support_map, ← List.map_tail]
    have hc : w'.IsCycle := hw.transfer he
    refine List.Nodup.map_on (fun a ha b hb h => ?_) hc.support_nodup
    have hl : a.isLeft = b.isLeft :=
      (same_side_of_mem_support w' (List.mem_of_mem_tail ha)).symm.trans
        (same_side_of_mem_support w' (List.mem_of_mem_tail hb))
    cases a <;> cases b <;> simp_all [foldSum]
  have hge : 4 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  exact hK ⟨(foldSum K) u, w'', k,
    isCycle_of_3_le_length_and_tail_nodup w'' (by omega) hnd, hk, hlen'⟩

private lemma degree_le_of_neighbors_embedding {V W : Type*} [Fintype V] [Fintype W]
    {K : SimpleGraph V} {Q : SimpleGraph W} [DecidableRel K.Adj] [DecidableRel Q.Adj]
    (f : V ↪ W) (v : V) (hf : ∀ y, K.Adj v y → Q.Adj (f v) (f y)) :
    K.degree v ≤ Q.degree (f v) := by
  have hsub : (K.neighborFinset v).map f ⊆ Q.neighborFinset (f v) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact Q.mem_neighborFinset _ _ |>.mpr (hf z (K.mem_neighborFinset _ _ |>.mp hz))
  simpa using Finset.card_le_card hsub

private lemma degree_add_one_le_of_new_neighbor {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {K : SimpleGraph V} {Q : SimpleGraph W}
    [DecidableRel K.Adj] [DecidableRel Q.Adj] (f : V ↪ W) (v : V)
    (hf : ∀ y, K.Adj v y → Q.Adj (f v) (f y)) {z : W} (hz : Q.Adj (f v) z)
    (hnew : z ∉ Set.range f) : K.degree v + 1 ≤ Q.degree (f v) := by
  have hsub : insert z ((K.neighborFinset v).map f) ⊆ Q.neighborFinset (f v) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Q.mem_neighborFinset _ _ |>.mpr hz
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
      exact Q.mem_neighborFinset _ _ |>.mpr (hf u (K.mem_neighborFinset _ _ |>.mp hu))
  have hz' : z ∉ (K.neighborFinset v).map f := by
    intro h
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
    exact hnew ⟨y, hy⟩
  simpa only [Finset.card_insert_of_notMem hz', Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub

/-- A graph of minimum degree three except at one vertex of degree at least two
can be doubled across a single bridge. The new graph has minimum degree three
and is power-of-two-cycle-free if the original graph is. -/
theorem bridge_double_repairs_one_defect {V : Type*} [Fintype V] {K : SimpleGraph V}
    [DecidableRel K.Adj] (x : V) (hx : 2 ≤ K.degree x)
    (hdeg : ∀ v ≠ x, 3 ≤ K.degree v)
    (hK : ¬ HasPowerOfTwoCycle K) :
    ∃ (Q : SimpleGraph (V ⊕ V)) (_ : DecidableRel Q.Adj),
      (∀ y, 3 ≤ Q.degree y) ∧ ¬ HasPowerOfTwoCycle Q := by
  classical
  let Q := K.sum K ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inr x)
  let l : V ↪ V ⊕ V := ⟨Sum.inl, Sum.inl_injective⟩
  let r : V ↪ V ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩
  have hl : ∀ v w, K.Adj v w → Q.Adj (l v) (l w) := fun _ _ h =>
    Or.inl ((SimpleGraph.sum_adj_inl).mpr h)
  have hr : ∀ v w, K.Adj v w → Q.Adj (r v) (r w) := fun _ _ h =>
    Or.inl ((SimpleGraph.sum_adj_inr).mpr h)
  have hb : Q.Adj (l x) (r x) :=
    Or.inr (by simp [SimpleGraph.edge_adj, l, r])
  refine ⟨Q, inferInstance, ?_, no_powerOfTwoCycle_bridge_double x hK⟩
  rintro (v | v)
  · by_cases he : v = x
    · subst v
      change 3 ≤ Q.degree (l x)
      have hh := degree_add_one_le_of_new_neighbor l x (hl x) hb (by simp [l, r])
      omega
    · exact (hdeg v he).trans (degree_le_of_neighbors_embedding l v (hl v))
  · by_cases he : v = x
    · subst v
      change 3 ≤ Q.degree (r x)
      have hh := degree_add_one_le_of_new_neighbor r x (hr x) hb.symm (by simp [l, r])
      omega
    · exact (hdeg v he).trans (degree_le_of_neighbors_embedding r v (hr v))


/-- Below half the order of an unrestricted minimum counterexample, even a single
degree-two exception is impossible in a power-of-two-cycle-free graph. -/
theorem minimal_counterexample_no_small_one_defect {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsMinimalErdosGyarfasCounterexample G)
    {V : Type*} [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hcard : 2 * Fintype.card V < n) (x : V) (hx : 2 ≤ K.degree x)
    (hdeg : ∀ v ≠ x, 3 ≤ K.degree v) (hno : ¬ HasPowerOfTwoCycle K) : False := by
  classical
  obtain ⟨Q, iq, hd, hn⟩ := bridge_double_repairs_one_defect x hx hdeg hno
  let _ : DecidableRel Q.Adj := iq
  have hcard' : Fintype.card (V ⊕ V) < n := by rw [Fintype.card_sum]; omega
  obtain ⟨v, _, hv⟩ := degeneracy2_of_no_powerOfTwoCycle_lt hG hcard' Q hn
    Finset.univ ⟨Sum.inl x, Finset.mem_univ _⟩
  have hvd : Q.degree v ≤ 2 := by
    rw [← Q.card_neighborFinset_eq_degree, Q.neighborFinset_eq_filter]
    exact hv
  exact (by omega : ¬ 3 ≤ Q.degree v) (hd v)

end TruthMines.ErdosGyarfasPowerTwoCycles
