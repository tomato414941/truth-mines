import TruthMines.ErdosGyarfasPowerTwoCycles.BipartizingCutData
import TruthMines.ErdosGyarfasPowerTwoCycles.CyclicShorePruning

/-! Equality at the first remaining degree of a bipartizing vertex. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- At degree eight, any bipartition off the apex splits its neighbours
four and four, all of degree three. The two parts off the apex also
have equal sizes and equal surplus above degree three. -/
theorem degree_eight_bipartizing_vertex_profile {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (hu : G.degree u = 8) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) :
    (∀ i : Bool, (apexCutDropped G u c i).card = 4) ∧
    (∀ v, G.Adj u v → G.degree v = 3) ∧
    (let X := Finset.univ.filter fun v => v ≠ u ∧ c v = false
     let Y := Finset.univ.filter fun v => v ≠ u ∧ c v = true
     X.card = Y.card ∧ shoreExcess G X = shoreExcess G Y) := by
  classical
  let F (i : Bool) := apexCutDropped G u c i
  let K (i : Bool) := apexCutGraph G u c i
  let d (i : Bool) := apexCutColour u c i
  have hNotU (i : Bool) : u ∉ F i := by simp [F, apexCutDropped]
  have hSum : (F false).card + (F true).card = 8 := by
    have h := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u) (p := fun v => c v = false)
    have he : (G.neighborFinset u).filter (fun v => ¬ c v = false) = F true := by
      ext v
      cases hv : c v <;> simp [F, apexCutDropped, hv]
    rw [he, G.card_neighborFinset_eq_degree, hu] at h
    exact h
  have hDeg (i : Bool) (v : Fin n) : (K i).degree v +
      (if v = u then (F i).card else if v ∈ F i then 1 else 0) = G.degree v :=
    apexCutGraph_degree_add_dropped G u c i hc v
  have hMin (i : Bool) (hi : (F i).card ≤ 4) (v : Fin n) : 2 ≤ (K i).degree v := by
    have h := hDeg i v
    have hg := hG.1.2.1 v
    by_cases hv : v = u
    · subst v
      rw [ite_eq_left rfl, hu] at h
      omega
    · rw [ite_eq_right hv] at h
      split at h <;> omega
  have hD (i : Bool) (hi : (F i).card ≤ 4) (v : Fin n) :
      (K i).degree v < 3 ↔ v ∈ F i ∧ G.degree v = 3 := by
    have h := hDeg i v
    have hg := hG.1.2.1 v
    by_cases hv : v = u
    · subst v
      rw [ite_eq_left rfl, hu] at h
      have hn := hNotU i
      simp [hu, hn]
      omega
    · rw [ite_eq_right hv] at h
      by_cases hf : v ∈ F i
      · rw [ite_eq_left hf] at h
        simp [hf]
        omega
      · rw [ite_eq_right hf, Nat.add_zero] at h
        simp [hf]
        omega
  let X (i : Bool) := Finset.univ.filter fun v => d i v = i
  let Y (i : Bool) := Finset.univ.filter fun v => d i v ≠ i
  have hB (i : Bool) : (K i).IsBipartiteWith (X i : Set (Fin n)) (Y i : Set (Fin n)) := by
    constructor
    · exact Set.disjoint_left.mpr fun v hv hw =>
        (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
    · intro a b h
      have hne : d i a ≠ d i b := h.2
      cases hi : i <;> cases ha : d i a <;> cases hb : d i b <;> simp_all [X, Y]
  let : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨G', iG', hG'⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  have hNo (i : Bool) : ¬ HasPowerOfTwoCycle (K i) := apexCutGraph_no_powerOfTwoCycle hG.1.2.2 u c i
  have hNotLow (i : Bool) (hi : (F i).card ≤ 4) : 3 < degreeDefectCount (K i) := by
    by_contra! hz
    exact no_bipartite_min_degree_two_three_defects hG' (by simp) (hMin i hi)
      (hNo i) hz (hB i)
  have hDefEq (i : Bool) (hi : (F i).card ≤ 4) : degreeDefectCount (K i) =
      ((F i).filter fun v => G.degree v = 3).card := by
    unfold degreeDefectCount
    apply congrArg Finset.card
    ext v
    simp [hD i hi v]
  have hAll (i : Bool) : (F i).card = 4 := by
    have hFour (j : Bool) : 4 ≤ (F j).card := by
      by_contra! h
      have hh := hNotLow j (by omega)
      rw [hDefEq j (by omega)] at hh
      have hl := Finset.card_filter_le (F j) (fun v => G.degree v = 3)
      omega
    have hFalse := hFour false
    have hTrue := hFour true
    cases i <;> omega
  have hC (i : Bool) (v : Fin n) (hv : v ∈ F i) : G.degree v = 3 := by
    have hh := hNotLow i (by rw [hAll])
    rw [hDefEq i (by rw [hAll])] at hh
    by_contra h
    have hsubset : (F i).filter (fun v => G.degree v = 3) ⊆ (F i).erase v := by
      intro x hx
      obtain ⟨hxF, hxd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hxd), hxF⟩
    have hl := Finset.card_le_card hsubset
    rw [Finset.card_erase_of_mem hv, hAll] at hl
    omega
  refine ⟨hAll, ?_, ?_⟩
  · intro v hv
    exact hC (c v) v (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hv, rfl⟩)
  have hCov (i : Bool) : X i ∪ Y i = Finset.univ := by ext v; simp [X, Y, em]
  have hDisj (i : Bool) : Disjoint (X i) (Y i) := Finset.disjoint_left.mpr fun v hv hw =>
    (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  have hCardXY (i : Bool) : (X i).card + (Y i).card = n := by
    rw [← Finset.card_union_of_disjoint (hDisj i), hCov, Finset.card_univ, Fintype.card_fin]
  have hFInside (i : Bool) (v : Fin n) (hv : v ∈ F i) : v ∈ X i := by
    have hne : v ≠ u := fun he => hNotU i (he ▸ hv)
    have hcl := (Finset.mem_filter.mp hv).2
    simp [X, d, apexCutColour, hne, hcl]
  have hqX (i : Bool) : ((X i).filter fun v => (K i).degree v = 2).card = 4 := by
    have he : ((X i).filter fun v => (K i).degree v = 2) = F i := by
      ext v
      constructor
      · intro hv
        have hl := (Finset.mem_filter.mp hv).2
        exact ((hD i (by rw [hAll]) v).mp (by omega)).1
      · intro hv
        have hl := (hD i (by rw [hAll]) v).mpr ⟨hv, hC i v hv⟩
        have hm := hMin i (by rw [hAll]) v
        exact Finset.mem_filter.mpr ⟨hFInside i v hv, by omega⟩
    rw [he, hAll]
  have hqY (i : Bool) : ((Y i).filter fun v => (K i).degree v = 2).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hv
    have hl := ((hD i (by rw [hAll]) v).mp (by omega)).1
    exact Finset.disjoint_left.mp (hDisj i) (hFInside i v hl) hy
  have hNonemptyX (i : Bool) : (X i).Nonempty := ⟨u, by simp [X, d, apexCutColour]⟩
  have hNonemptyY (i : Bool) : (Y i).Nonempty := by
    have h := hMin i (by rw [hAll]) u
    obtain ⟨v, hv⟩ := ((K i).degree_pos_iff_exists_adj u).mp (by omega)
    have huX : u ∈ X i := by simp [X, d, apexCutColour]
    exact ⟨v, (hB i).mem_of_mem_adj huX hv⟩
  have hExGe (i : Bool) : shoreExcess (K i) (Y i) ≤ shoreExcess (K i) (X i) := by
    by_contra! hh
    have h := vertex_minimum_bipartite_shore_excess_inequality hG (hNo i)
      (hMin i (by rw [hAll])) (hB i).symm (by rw [Nat.add_comm, hCardXY]) (hNonemptyX i)
      hh.le (Or.inr hh)
    rw [hqY, hqX] at h
    omega
  have hGap (i : Bool) : shoreExcess (K i) (X i) = shoreExcess (K i) (Y i) + 1 ∧
      (X i).card = (Y i).card + 1 := by
    have h := vertex_minimum_bipartite_shore_excess_inequality hG (hNo i)
      (hMin i (by rw [hAll])) (hB i) (hCardXY i).le (hNonemptyY i)
      (hExGe i) (Or.inl (by rw [hqX, hqY]; decide))
    rw [hqX, hqY] at h
    have hx := shore_degree_sum_add_count_two (K i) (X i) (fun v _ => hMin i (by rw [hAll]) v)
    have hy := shore_degree_sum_add_count_two (K i) (Y i) (fun v _ => hMin i (by rw [hAll]) v)
    rw [hqX] at hx
    rw [hqY] at hy
    have hb := (K i).isBipartiteWith_sum_degrees_eq (s := X i) (t := Y i) (hB i)
    have hxle := hExGe i
    constructor <;> omega
  let X0 := Finset.univ.filter fun v => v ≠ u ∧ c v = false
  let Y0 := Finset.univ.filter fun v => v ≠ u ∧ c v = true
  have hX0 : X false = insert u X0 := by
    ext v
    by_cases huv : v = u <;> simp [X, d, apexCutColour, X0, huv]
  have hY0 : Y false = Y0 := by
    ext v
    by_cases huv : v = u <;> cases hv : c v <;> simp [Y, d, apexCutColour, Y0, huv, hv]
  have hu0 : u ∉ X0 := by simp [X0]
  have hXCount : (X false).card = X0.card + 1 := by rw [hX0, Finset.card_insert_of_notMem hu0]
  have hEx (v : Fin n) (hv : v ≠ u) : (K false).degree v - 3 = G.degree v - 3 := by
    have hh := hDeg false v
    by_cases h : v ∈ F false
    · have hv3 := hC false v h
      rw [ite_eq_right hv, ite_eq_left h, hv3] at hh
      omega
    · rw [ite_eq_right hv, ite_eq_right h, Nat.add_zero] at hh
      rw [hh]
  have hXEx : shoreExcess (K false) (X false) = shoreExcess G X0 + 1 := by
    unfold shoreExcess
    rw [hX0, Finset.sum_insert hu0]
    have huK := hDeg false u
    simp [hAll, hu] at huK
    have hSum : (∑ v ∈ X0, ((K false).degree v - 3)) = ∑ v ∈ X0, (G.degree v - 3) :=
      Finset.sum_congr rfl (fun v hv => hEx v (Finset.mem_filter.mp hv).2.1)
    rw [hSum]
    omega
  have hYEx : shoreExcess (K false) (Y false) = shoreExcess G Y0 := by
    unfold shoreExcess
    rw [hY0]
    exact Finset.sum_congr rfl (fun v hv => hEx v (Finset.mem_filter.mp hv).2.1)
  have ⟨hp, hc⟩ := hGap false
  rw [hXEx, hYEx] at hp
  rw [hXCount, hY0] at hc
  change X0.card = Y0.card ∧ shoreExcess G X0 = shoreExcess G Y0
  exact ⟨Nat.add_right_cancel hc, Nat.add_right_cancel hp⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
