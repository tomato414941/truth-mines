import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreBalance

/-!
# Arbitrary-degree bipartite shores with at most three degree defects
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- Count vertices of degree below three, not their summed deficits. -/
def degreeDefectCount {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  (Finset.univ.filter fun x => H.degree x < 3).card

private theorem no_oriented_small_defect {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hno : ¬ HasPowerOfTwoCycle H) (hmin : ∀ x, 2 ≤ H.degree x)
    {X Y : Finset V} (hb : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcard : X.card + Y.card ≤ n) (hy2 : 2 ≤ Y.card)
    (hQ : (X.filter fun x => H.degree x = 2).card +
      (Y.filter fun x => H.degree x = 2).card ≤ 3)
    (hE : shoreExcess H Y ≤ shoreExcess H X)
    (hEqual : shoreExcess H X = shoreExcess H Y →
      (X.filter fun x => H.degree x = 2).card ≤ 2)
    (hNontriv : 0 < (X.filter fun x => H.degree x = 2).card +
      (Y.filter fun x => H.degree x = 2).card ∨ shoreExcess H Y < shoreExcess H X) : False := by
  classical
  let qx := (X.filter fun x => H.degree x = 2).card
  let qy := (Y.filter fun x => H.degree x = 2).card
  let S := X.filter fun x => H.degree x ≠ 2
  have hsCard : S.card = X.card - qx := by
    have h := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => H.degree x = 2)
    change qx + S.card = X.card at h
    omega
  have hsEx : shoreExcess H S = shoreExcess H X := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxs
    have hdeg : H.degree x = 2 := by simpa [S, hx] using hxs
    simp [hdeg]
  have hDegrees := H.isBipartiteWith_sum_degrees_eq (s := X) (t := Y) hb
  have hDX := shore_degree_sum_add_count_two H X (fun x _ => hmin x)
  have hDY := shore_degree_sum_add_count_two H Y (fun y _ => hmin y)
  have hBal : 3 * X.card + shoreExcess H X + qy = 3 * Y.card + shoreExcess H Y + qx := by
    change _ + qx = _ at hDX
    change _ + qy = _ at hDY
    omega
  have hqx : qx ≤ X.card := Finset.card_filter_le _ _
  obtain ⟨hsSize, hEnough⟩ := three_defect_side_arithmetic X.card Y.card qx qy
    (shoreExcess H X) (shoreExcess H Y) hqx hQ hE hEqual hNontriv hBal
  have hsN : S.Nonempty := by
    by_contra hs
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hs
    have hZero : shoreExcess H S = 0 := by simp [hEmpty, shoreExcess]
    have hZeroX : shoreExcess H X = 0 := hsEx ▸ hZero
    have hSz : S.card = 0 := by simp [hEmpty]
    omega
  refine no_small_balanced_branch_set hG hno (S := S) (T := Y)
    (fun v hv hs => Set.disjoint_right.mp hb.disjoint hv (Finset.mem_filter.mp hs).1)
    (by omega) hsN (fun x hx y he => hb.mem_of_mem_adj (Finset.mem_filter.mp hx).1 he)
    (fun x hx => by have hh := hmin x; have he := (Finset.mem_filter.mp hx).2; omega)
    (by rwa [hsEx]) (by rw [hsEx]; omega)

private theorem no_balanced_side_with_cubic {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hno : ¬ HasPowerOfTwoCycle H) (hmin : ∀ x, 3 ≤ H.degree x)
    {X Y : Finset V} (hb : H.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcard : X.card + Y.card ≤ n) (hEq : X.card = Y.card)
    (hE : shoreExcess H X = shoreExcess H Y)
    (x : V) (hx : x ∈ X) (hcubic : H.degree x = 3) : False := by
  classical
  let S := X.erase x
  have hsCard : S.card = X.card - 1 := Finset.card_erase_of_mem hx
  have hx3 : 3 ≤ X.card := by
    have he := H.isBipartiteWith_degree_le hb hx
    rw [hcubic, ← hEq] at he
    exact he
  have hsN : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsEx : shoreExcess H S = shoreExcess H X := by
    apply Finset.sum_subset (Finset.erase_subset x X)
    intro z hz hzs
    have hzx : z = x := by simpa [S, hz] using hzs
    change H.degree z - 3 = 0
    rw [hzx, hcubic]
  exact no_small_balanced_branch_set hG hno (S := S) (T := Y)
    (fun y hy hz => Set.disjoint_right.mp hb.disjoint hy (Finset.mem_erase.mp hz).2)
    (by omega) hsN (fun y hy _ hadj => hb.mem_of_mem_adj (Finset.mem_erase.mp hy).2 hadj)
    (fun y _ => hmin y) (by omega) (by omega)

private theorem no_all_high_at_most_order {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hmin : ∀ x, 4 ≤ H.degree x)
    (hno : ¬ HasPowerOfTwoCycle H) : False := by
  classical
  let x : V := Classical.arbitrary V
  let T : Finset V := Finset.univ.erase x
  let K := H.induce (T : Set V)
  have hCardT : T.card = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hdeg (v : ↥(T : Set V)) : 3 ≤ K.degree v := by
    have he : K.degree v + (if H.Adj v.1 x then 1 else 0) = H.degree v.1 :=
      degree_induce_erase_one H x v
    have hd := hmin v.1
    split at he <;> omega
  have hTpos : 0 < T.card := by have h := H.degree_lt_card_verts x; have hd := hmin x; omega
  have hlt : Fintype.card ↥(T : Set V) < n := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    omega
  let z : ↥T := ⟨(Finset.card_pos.mp hTpos).choose, (Finset.card_pos.mp hTpos).choose_spec⟩
  obtain ⟨v, _, hv⟩ := degeneracy2_of_no_powerOfTwoCycle_lt hG hlt K
    (no_powerOfTwoCycle_induce hno) Finset.univ ⟨z, Finset.mem_univ _⟩
  have hle : K.degree v ≤ 2 := by
    rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter]
    exact hv
  have hd := hdeg v
  omega

/-- Even with arbitrary high degrees, a nonempty bipartite graph of minimum
degree two with at most three degree-two vertices and no dyadic cycle has order
strictly greater than the unrestricted minimum counterexample. -/
theorem no_bipartite_min_degree_two_three_defects {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hmin : ∀ x, 2 ≤ H.degree x)
    (hno : ¬ HasPowerOfTwoCycle H) (hq : degreeDefectCount H ≤ 3)
    {X Y : Finset V} (hb : H.IsBipartiteWith (X : Set V) (Y : Set V)) : False := by
  classical
  have hout : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hb.disjoint hx hy
  have hcov : ∀ x, x ∈ X ∨ x ∈ Y := by
    intro x
    have hd := hmin x
    obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
    rcases hb.mem_of_adj hy with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsize : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hout, ← Finset.card_univ]
    congr 1
    ext x
    simp [hcov x]
  have htw (A B : Finset V) (hh : H.IsBipartiteWith (A : Set V) (B : Set V)) :
      2 ≤ A.card ∧ 2 ≤ B.card := by
    let x : V := Classical.arbitrary V
    have hd := hmin x
    obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj x).mp (by omega)
    rcases hh.mem_of_adj hy with h | h
    · exact ⟨(hmin y).trans (H.isBipartiteWith_degree_le' hh h.2),
        (hmin x).trans (H.isBipartiteWith_degree_le hh h.1)⟩
    · exact ⟨(hmin x).trans (H.isBipartiteWith_degree_le' hh h.1),
        (hmin y).trans (H.isBipartiteWith_degree_le hh h.2)⟩
  obtain ⟨hx2, hy2⟩ := htw X Y hb
  let qx := (X.filter fun x => H.degree x = 2).card
  let qy := (Y.filter fun x => H.degree x = 2).card
  let ex := shoreExcess H X
  let ey := shoreExcess H Y
  have hqt : qx + qy ≤ 3 := by
    have hd : Disjoint (X.filter fun x => H.degree x = 2) (Y.filter fun x => H.degree x = 2) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hout
    change (X.filter fun x => H.degree x = 2).card + (Y.filter fun x => H.degree x = 2).card ≤ 3
    rw [← Finset.card_union_of_disjoint hd]
    apply (Finset.card_le_card (t := Finset.univ.filter fun x => H.degree x < 3) ?_).trans hq
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    all_goals
      have hd := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hvMin : ∀ x, qx = 0 → qy = 0 → 3 ≤ H.degree x := by
    intro x hqx hqy
    by_contra! hl
    have hd := hmin x
    have h2 : H.degree x = 2 := by omega
    rcases hcov x with hx | hy
    · have hp : 0 < qx := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h2⟩⟩
      omega
    · have hp : 0 < qy := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hy, h2⟩⟩
      omega
  by_cases hex : ex = ey
  · by_cases hq0 : qx + qy = 0
    · have hge3 (x : V) : 3 ≤ H.degree x := hvMin x (by omega) (by omega)
      have hDX := shore_degree_sum_add_count_two H X (fun x _ => hmin x)
      have hDY := shore_degree_sum_add_count_two H Y (fun y _ => hmin y)
      change _ + qx = 3 * X.card + ex at hDX
      change _ + qy = 3 * Y.card + ey at hDY
      have hDegrees := H.isBipartiteWith_sum_degrees_eq (s := X) (t := Y) hb
      have heq : X.card = Y.card := by omega
      by_cases hc : ∃ x, H.degree x = 3
      · obtain ⟨x, hcx⟩ := hc
        rcases hcov x with hx | hy
        · exact no_balanced_side_with_cubic hG hno hge3 hb (hsize.le.trans hcard) heq hex x hx hcx
        · exact no_balanced_side_with_cubic hG hno hge3 hb.symm (by omega) heq.symm hex.symm x hy hcx
      · exact no_all_high_at_most_order hG hcard (fun x => by have hd := hge3 x; have hc' : H.degree x ≠ 3 := fun hx => hc ⟨x, hx⟩; omega) hno
    · by_cases hleft : qx ≤ 2
      · exact no_oriented_small_defect hG hno hmin hb (hsize.le.trans hcard) hy2 hqt
          (by omega : ey ≤ ex) (fun _ => hleft) (Or.inl (by omega : 0 < qx + qy))
      · exact no_oriented_small_defect hG hno hmin hb.symm (by omega) hx2
          (by omega : qy + qx ≤ 3) (by omega : ex ≤ ey)
          (fun _ => (by omega : qy ≤ 2)) (Or.inl (by omega : 0 < qy + qx))
  · by_cases hlt : ey < ex
    · exact no_oriented_small_defect hG hno hmin hb (hsize.le.trans hcard) hy2 hqt
        hlt.le (fun e => (hex e).elim) (Or.inr hlt)
    · have hh : ex < ey := by omega
      exact no_oriented_small_defect hG hno hmin hb.symm (by omega) hx2
        (by omega : qy + qx ≤ 3) hh.le (fun e => (hex e.symm).elim) (Or.inr hh)

end TruthMines.ErdosGyarfasPowerTwoCycles
