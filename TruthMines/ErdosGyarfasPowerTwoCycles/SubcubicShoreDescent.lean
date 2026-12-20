import TruthMines.ErdosGyarfasPowerTwoCycles.SubcubicShoreBasics
import TruthMines.ErdosGyarfasPowerTwoCycles.ThreeColourDescent

/-! Construct the strictly smaller cyclic shore for the 4-, 5-, and one-sided 6-deficit profiles. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- Above total deficit three, the eligible profiles have exactly two more
rows than cubic columns on a smaller part. -/
theorem small_shore_deficit_profiles (a b qa qb : ℕ) (horder : a ≤ b)
    (hBal : 3 * a + qb = 3 * b + qa) (hLarge : 4 ≤ qa + qb)
    (hSmall : qa + qb ≤ 5 ∨ (qa + qb ≤ 6 ∧ (qa = 0 ∨ qb = 0))) :
    (qa = 2 ∧ qb = 2) ∨ (qa = 1 ∧ qb = 4) ∨ (qa = 0 ∧ qb = 6) := by omega

private theorem card_filter_subtype {V : Type*} (X : Finset V)
    (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : ↥X => p x.1).card = (X.filter p).card := by
  classical
  refine Finset.card_bij (fun z _ => z.1) (fun z hz => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
  · exact Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩
  · obtain ⟨hzX, hp⟩ := Finset.mem_filter.mp hz
    exact ⟨⟨z, hzX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

private theorem card_bipartite_incidence_row {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V}
    (hB : H.IsBipartiteWith (X : Set V) (Y : Set V)) (y : ↥Y) :
    (Finset.univ.filter fun x : ↥X => H.Adj x.1 y.1).card = H.degree y.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ => z.1) (fun z hz => ?_)
    (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
  · exact (H.mem_neighborFinset y.1 z.1).mpr (Finset.mem_filter.mp hz).2.symm
  · have ha := (H.mem_neighborFinset y.1 z).mp hz
    refine ⟨⟨z, hB.mem_of_mem_adj' y.2 ha.symm⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm⟩

private theorem bipartite_min_two_side_card_ge_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V}
    (hB : H.IsBipartiteWith (X : Set V) (Y : Set V)) (hX : X.Nonempty)
    (hLo : ∀ v, 2 ≤ H.degree v) (hNo : ¬ HasPowerOfTwoCycle H) : 3 ≤ Y.card := by
  classical
  have h2 := (hLo hX.choose).trans (H.isBipartiteWith_degree_le hB hX.choose_spec)
  by_contra! hlt
  have hCard : Y.card = 2 := by omega
  obtain ⟨y, z, hyz, hY⟩ := Finset.card_eq_two.mp hCard
  have hYN (v : V) (hv : v ∈ X) : H.neighborFinset v = Y := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact hB.mem_of_mem_adj hv ((H.mem_neighborFinset v w).mp hw)
    · rw [hCard, H.card_neighborFinset_eq_degree]
      exact hLo v
  have hy : y ∈ Y := by simp [hY]
  have hz : z ∈ Y := by simp [hY]
  have hYNeighbors : 1 < (H.neighborFinset y).card := by
    rw [H.card_neighborFinset_eq_degree]
    exact hLo y
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hYNeighbors
  have e₁ := (H.mem_neighborFinset y a).mp ha
  have e₂ := (H.mem_neighborFinset y b).mp hb
  have haX : a ∈ X := hB.mem_of_mem_adj' hy e₁.symm
  have hbX : b ∈ X := hB.mem_of_mem_adj' hy e₂.symm
  have haZ : H.Adj a z := (H.mem_neighborFinset a z).mp (hYN a haX ▸ hz)
  have hbZ : H.Adj b z := (H.mem_neighborFinset b z).mp (hYN b hbX ▸ hz)
  exact hNo (has4Cycle_imp_hasPowerOfTwoCycle ⟨a, y, b, z, hab, hyz,
    e₁.symm, e₂, hbZ, haZ.symm⟩)

/-- For the admissible subcubic profiles within the selected-incidence order
bound, a contradiction or a smaller cyclic shore of deficit at most four
results. No embedding of the auxiliary graph into the minimum counterexample
is required. -/
theorem exists_smaller_subcubic_cyclic_shore {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : 2 * Fintype.card V + 6 < 3 * n) (hNonempty : Nonempty V)
    (hNo : ¬ HasPowerOfTwoCycle H)
    (hLo : ∀ v, 2 ≤ H.degree v) (hHi : ∀ v, H.degree v ≤ 3) (c : V → Bool)
    (hc : ∀ v w, H.Adj v w → c v ≠ c w)
    (hDef : subcubicDeficit H ≤ 5 ∨
      (subcubicDeficit H ≤ 6 ∧ ∃ j, ∀ v, H.degree v < 3 → c v = j)) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj)
        (d : W → Bool),
      Fintype.card W < Fintype.card V ∧ ¬ HasPowerOfTwoCycle J ∧
      (∀ v w, J.Adj v w → d v ≠ d w) ∧ (∀ v, J.degree v ≤ 3) ∧ subcubicDeficit J ≤ 4 ∧
      ∃ (v : W) (p : J.Walk v v), p.IsCycle := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Bool,
      (Finset.univ.filter fun v => c v = i).card ≤ (Finset.univ.filter fun v => c v ≠ i).card := by
    by_cases h : (Finset.univ.filter fun v => c v = false).card ≤
        (Finset.univ.filter fun v => c v ≠ false).card
    · exact ⟨false, h⟩
    · have e₁ : (Finset.univ.filter fun v => c v = true) =
          (Finset.univ.filter fun v => c v ≠ false) := by ext v; cases hv : c v <;> simp [hv]
      have e₂ : (Finset.univ.filter fun v => c v ≠ true) =
          (Finset.univ.filter fun v => c v = false) := by ext v; cases hv : c v <;> simp [hv]
      exact ⟨true, by rw [e₁, e₂]; omega⟩
  let X := Finset.univ.filter fun v => c v = i
  let Y := Finset.univ.filter fun v => c v ≠ i
  change X.card ≤ Y.card at hi
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun v hv hw =>
    (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  have hUnion : X ∪ Y = Finset.univ := by ext v; simp [X, Y, em]
  have hCardXY : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hXY, hUnion, Finset.card_univ]
  have hB : H.IsBipartiteWith (X : Set V) (Y : Set V) := by
    constructor
    · exact Set.disjoint_left.mpr (Finset.disjoint_left.mp hXY)
    · intro v w hvw
      have hh := hc v w hvw
      cases hi : i <;> cases hv : c v <;> cases hw : c w <;> simp_all [X, Y]
  let qa := (X.filter fun v => H.degree v = 2).card
  let qb := (Y.filter fun v => H.degree v = 2).card
  let A := X.filter fun v => H.degree v = 3
  have hAX : A ⊆ X := Finset.filter_subset _ _
  have hSplitA : A.card + qa = X.card := by
    have he : (X.filter fun v => ¬ H.degree v = 2) = A := by
      ext v
      simp only [Finset.mem_filter, A]
      by_cases hv : v ∈ X <;> simp [hv]
      have hlo := hLo v
      have hhi := hHi v
      omega
    rw [← he]
    simpa [qa, Nat.add_comm] using
      Finset.card_filter_add_card_filter_not (s := X) (p := fun v => H.degree v = 2)
  have hDsum : subcubicDeficit H = qa + qb := by
    rw [subcubicDeficit, ← hUnion, Finset.sum_union hXY]
    congr 1
    · exact subcubic_deficit_on_set_eq_degree_two_count H X (fun v _ => hLo v) (fun v _ => hHi v)
    · exact subcubic_deficit_on_set_eq_degree_two_count H Y (fun v _ => hLo v) (fun v _ => hHi v)
  have hBal : 3 * X.card + qb = 3 * Y.card + qa := by
    have hx := shore_degree_sum_add_count_two H X (fun v _ => hLo v)
    have hy := shore_degree_sum_add_count_two H Y (fun v _ => hLo v)
    have he (S : Finset V) : shoreExcess H S = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      have hv := hHi v
      omega
    rw [he, Nat.add_zero] at hx hy
    have h := H.isBipartiteWith_sum_degrees_eq (s := X) (t := Y) hB
    change _ + qa = _ at hx
    change _ + qb = _ at hy
    omega
  have hSmall : qa + qb ≤ 5 ∨ (qa + qb ≤ 6 ∧ (qa = 0 ∨ qb = 0)) := by
    rw [hDsum] at hDef
    rcases hDef with h | ⟨h, j, hj⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      by_cases hj' : j = i
      · right
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hY, hd⟩ := Finset.mem_filter.mp hv
        have hc' := hj v (by omega)
        exact (Finset.mem_filter.mp hY).2 (hc'.trans hj')
      · left
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hX, hd⟩ := Finset.mem_filter.mp hv
        have hc' := hj v (by omega)
        exact hj' (hc'.symm.trans (Finset.mem_filter.mp hX).2)
  have hRowOrder : 4 * Y.card + 2 < 3 * n := by omega
  have hXne : X.Nonempty := by
    obtain ⟨v⟩ := hNonempty
    by_cases he : c v = i
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    · have hv : v ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v).mp (by have hh := hLo v; omega)
      exact ⟨w, hB.mem_of_mem_adj' hv hw.symm⟩
  have hYge := bipartite_min_two_side_card_ge_three hB hXne hLo hNo
  have hCubic : A.Nonempty := Finset.card_pos.mp (by omega)
  let N (y : ↥Y) : Finset ↥X := Finset.univ.filter fun x => H.Adj x.1 y.1
  let P := reverseIncidence N
  have hN (y : ↥Y) : (N y).card = H.degree y.1 := card_bipartite_incidence_row hB y
  have hPN (x : ↥X) : P x = Finset.univ.filter fun y => H.Adj x.1 y.1 := by ext y; simp [P, N, reverseIncidence]
  have hPSize (x : ↥X) : (P x).card = H.degree x.1 := by
    rw [hPN]
    simpa only [H.adj_comm] using card_bipartite_incidence_row hB.symm x
  have hRev (y : ↥Y) : reverseIncidence P y = N y := by ext x; simp [P, reverseIncidence]
  have hOutY (v : V) (hv : v ∈ Y) : v ∉ X := Finset.disjoint_right.mp hXY hv
  have hOutX (v : V) (hv : v ∈ X) : v ∉ Y := Finset.disjoint_left.mp hXY hv
  have hAdj (x : ↥X) (y : ↥Y) (h : y ∈ P x) : H.Adj y.1 x.1 := by
    rw [hPN] at h
    exact (Finset.mem_filter.mp h).2.symm
  have hReg (x : ↥X) (hx : x.1 ∈ A) : incidenceValence N x = 3 :=
    (hPSize x).trans (Finset.mem_filter.mp hx).2
  by_cases hFew : qa + qb ≤ 3
  · exfalso
    let e : ↥A ↪ ↥X := ⟨fun x => ⟨x.1, hAX x.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : ↥X => x.1) h)⟩
    let R := restrictIncidence e N
    have hr (y : ↥Y) (x : ↥A) : x ∈ R y ↔ e x ∈ N y := Finset.mem_preimage
    have hCap (y : ↥Y) : (R y).card ≤ 3 := by
      have hsub : (R y).map e ⊆ N y := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact (hr y a).mp ha
      have h := Finset.card_le_card hsub
      rw [Finset.card_map, hN] at h
      exact h.trans (hHi y.1)
    have hVal (x : ↥A) : incidenceValence R x = 3 := by
      unfold incidenceValence
      simp_rw [hr]
      exact hReg (e x) x.2
    have h := counterexample_cubic_incidence_add_two_le_rows_of_order hG hNo
      (fun y hy ha => hOutY y hy (hAX ha)) (Or.inr hRowOrder) R hCap
      (fun y x hx => (Finset.mem_filter.mp ((hr y x).mp hx)).2)
      hCubic hVal
    omega
  have hP := small_shore_deficit_profiles X.card Y.card qa qb hi hBal (by omega) hSmall
  have hCodim : Y.card = A.card + 2 := by rcases hP with h | h | h <;> omega
  have hLow (x : ↥X) (hx : x.1 ∉ A) : incidenceValence N x = 2 := by
    change (P x).card = 2
    rw [hPSize]
    have a := hLo x.1
    have b := hHi x.1
    have e : H.degree x.1 ≠ 3 := fun h => hx (Finset.mem_filter.mpr ⟨x.2, h⟩)
    omega
  obtain ⟨l, hThree, hTwo⟩ := counterexample_has_three_colour_shore_labels hG hNo hAX hOutY
    (Or.inr hRowOrder) (fun _ _ => Or.inr hRowOrder) hCodim N
    (fun y => (hN y).trans_le (hHi y.1)) (fun y x h => (Finset.mem_filter.mp h).2) hReg hLow
  let k := if qa = 0 then 4 else 3
  have hK : 2 * (((Finset.univ : Finset ↥X).filter fun x => (P x).card = 2).card +
      ((Finset.univ : Finset ↥Y).filter fun y => (reverseIncidence P y).card = 2).card) < 3 * (k + 1) := by
    simp only [hPSize, hRev, hN]
    rw [card_filter_subtype X (fun v => H.degree v = 2),
      card_filter_subtype Y (fun v => H.degree v = 2)]
    change 2 * (qa + qb) < 3 * (k + 1)
    rcases hP with h | h | h <;> simp [k, h.1, h.2]
  obtain ⟨W, iW, J, iJ, d, hCardW, hNoJ, hd, hSubJ, hDefJ, hEdge, hMinJ⟩ :=
    exists_three_colour_compressed_shore hNo hOutX P hAdj
      (fun x => by rw [hPSize]; have a := hLo x.1; have b := hHi x.1; omega)
      ⟨⟨hCubic.choose, hAX hCubic.choose_spec⟩, by rw [hPSize]; exact (Finset.mem_filter.mp hCubic.choose_spec).2⟩
      (fun y => by rw [hRev, hN]; have a := hLo y.1; have b := hHi y.1; omega)
      l
      (fun x hx j => by
        have hA : x.1 ∈ A := Finset.mem_filter.mpr ⟨x.2, (hPSize x).symm.trans hx⟩
        simpa [P, reverseIncidence] using hThree x hA j)
      (fun x hx => by
        have hA : x.1 ∉ A := by
          intro h
          have he := (Finset.mem_filter.mp h).2
          have hz := (hPSize x).symm.trans hx
          omega
        intro a ha b hb he
        exact hTwo x hA (by simpa [P, reverseIncidence] using ha)
          (by simpa [P, reverseIncidence] using hb) he)
      k hK
  let _ : Fintype W := iW
  let _ : DecidableRel J.Adj := iJ
  have hK4 : k ≤ 4 := by dsimp [k]; split <;> decide
  have hXL : 0 < X.card := Finset.card_pos.mpr ⟨hCubic.choose, hAX hCubic.choose_spec⟩
  refine ⟨W, iW, J, iJ, d, by omega, hNoJ, hd, hSubJ, hDefJ.trans hK4, ?_⟩
  by_cases hqa : qa = 0
  · let : Nonempty W := ⟨hEdge.choose⟩
    have hAll (x : ↥X) : (P x).card = 3 := by
      rw [hPSize]
      have he : H.degree x.1 ≠ 2 := by
        intro h
        have hp : 0 < qa := Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩
        omega
      have hLo' := hLo x.1
      have hHi' := hHi x.1
      omega
    exact has_cycle_of_min_degree_two (hMinJ hAll)
  · exact subcubic_has_cycle_of_edge_and_deficit_le_three hSubJ
      (by simpa [k, hqa] using hDefJ) hEdge

end TruthMines.ErdosGyarfasPowerTwoCycles
