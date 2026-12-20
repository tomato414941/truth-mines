import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreBalance

/-!
# A quantitative obstruction for arbitrary degree and defect counts
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- Orient the shore so that its branch side has at least as much surplus
above degree three as its centre side. If it has any degree-two vertex or
the surplus inequality is strict, the larger surplus is bounded by both
degree-two counts. No cap on the maximum degree or on either defect count
is assumed. -/
theorem vertex_minimum_bipartite_shore_excess_inequality
    {n : ℕ} {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hNo : ¬ HasPowerOfTwoCycle H) (hMin : ∀ x, 2 ≤ H.degree x)
    {X Y : Finset V} (hb : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (hCard : X.card + Y.card ≤ n) (hY : Y.Nonempty)
    (hEx : shoreExcess H Y ≤ shoreExcess H X)
    (hNontriv : 0 < (X.filter fun x => H.degree x = 2).card +
      (Y.filter fun x => H.degree x = 2).card ∨ shoreExcess H Y < shoreExcess H X) :
    2 * shoreExcess H X + 6 ≤ 2 * shoreExcess H Y +
      2 * (X.filter fun x => H.degree x = 2).card + (Y.filter fun x => H.degree x = 2).card := by
  classical
  obtain ⟨G', iG', hLex⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  let qx := (X.filter fun x => H.degree x = 2).card
  let qy := (Y.filter fun x => H.degree x = 2).card
  let S := X.filter fun x => H.degree x ≠ 2
  have hqx : qx ≤ X.card := Finset.card_filter_le _ _
  have hs : S.card = X.card - qx := by
    have h := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => H.degree x = 2)
    change qx + S.card = X.card at h
    omega
  have hsEx : shoreExcess H S = shoreExcess H X := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxs
    have hdeg : H.degree x = 2 := by simpa [S, hx] using hxs
    simp [hdeg]
  have hdx := shore_degree_sum_add_count_two H X (fun x _ => hMin x)
  have hdy := shore_degree_sum_add_count_two H Y (fun y _ => hMin y)
  have hds := H.isBipartiteWith_sum_degrees_eq (s := X) (t := Y) hb
  change _ + qx = _ at hdx
  change _ + qy = _ at hdy
  have hBal : 3 * X.card + shoreExcess H X + qy = 3 * Y.card + shoreExcess H Y + qx := by omega
  have hSmall : 2 * S.card < n := by
    change 0 < qx + qy ∨ _ at hNontriv
    omega
  change 2 * shoreExcess H X + 6 ≤ 2 * shoreExcess H Y + 2 * qx + qy
  by_contra! h
  have hEnough : Y.card + shoreExcess H Y ≤ S.card + shoreExcess H S + 1 := by omega
  have hsN : S.Nonempty := by
    by_contra hEmpty
    have hE := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hs0 : S.card = 0 := by simp [hE]
    have hsE : shoreExcess H S = 0 := by simp [shoreExcess, hE]
    obtain ⟨y, hy⟩ := hY
    obtain ⟨x, hx⟩ := (H.degree_pos_iff_exists_adj y).mp (by have h := hMin y; omega)
    have hxX : x ∈ X := hb.mem_of_mem_adj' hy hx.symm
    have hY2 : 2 ≤ Y.card := (hMin x).trans (H.isBipartiteWith_degree_le hb hxX)
    omega
  exact no_small_balanced_branch_set hLex hNo (S := S) (T := Y)
    (fun v hv hs => Set.disjoint_right.mp hb.disjoint hv (Finset.mem_filter.mp hs).1)
    hSmall hsN (fun x hx _ he => hb.mem_of_mem_adj (Finset.mem_filter.mp hx).1 he)
    (fun x hx => by have hh := hMin x; have he := (Finset.mem_filter.mp hx).2; omega)
    (by rwa [hsEx]) hEnough

end TruthMines.ErdosGyarfasPowerTwoCycles
