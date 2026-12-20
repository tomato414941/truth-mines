import TruthMines.ErdosGyarfasPowerTwoCycles.UniqueHighApexTrim
import TruthMines.ErdosGyarfasPowerTwoCycles.BipartizingCutData
import TruthMines.ErdosGyarfasPowerTwoCycles.LowDegreeBipartizingVertex
import TruthMines.ErdosGyarfasPowerTwoCycles.ThinBipartiteInterface

/-! Branch-incidence bounds for the two colours off a bipartizing apex. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators Sym2

/-- In every bipartition off a bipartizing apex, each colour contains
at least four neighbours of the apex. -/
theorem bipartizing_apex_each_colour_ge_four {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) (i : Bool) :
    4 ≤ (apexCutDropped G u c i).card := by
  classical
  let F := apexCutDropped G u c i
  let J := apexCutGraph G u c i
  change 4 ≤ F.card
  by_contra! hF
  have hu8 := bipartizing_vertex_degree_ge_eight hG u c hc
  have huF : u ∉ F := by simp [F, apexCutDropped]
  have hD : subcubicDeficit J ≤ F.card := by
    rw [subcubicDeficit, ← Finset.filter_univ_mem F, Finset.card_filter]
    apply Finset.sum_le_sum
    intro v _
    have he := apexCutGraph_degree_add_dropped G u c i hc v
    change J.degree v + (if v = u then F.card else if v ∈ F then 1 else 0) = _ at he
    have hl := hG.1.2.1 v
    by_cases hv : v = u
    · subst v
      simp only [ite_true] at he
      simp only [huF, ite_false]
      omega
    · simp only [hv, ite_false] at he
      by_cases hvF : v ∈ F <;> simp only [hvF, ite_true, ite_false] at he ⊢ <;> omega
  have hA : J.IsAcyclic := by
    intro v p
    exact vertex_minimum_excludes_cyclic_bipartite_shore_three_defects hG (by simp)
      (apexCutGraph_no_powerOfTwoCycle hG.1.2.2 u c i)
      ((degree_defect_count_le_total J).trans (hD.trans (by omega)))
      (apexCutColour u c i) (fun _ _ h => h.2) v p
  let _ : Nonempty (Fin n) := ⟨u⟩
  have h := (acyclic_card_add_two_le_total_deficit J hA).trans hD
  rw [Fintype.card_fin] at h
  have hn := G.degree_lt_card_verts u
  rw [Fintype.card_fin] at hn
  omega

/-- When some branch vertex is high, the incidence rank argument keeps
track of the actual row sizes, rather than the full degree of each row. -/
theorem high_branch_actual_row_excess_bound {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hNo : ¬ HasPowerOfTwoCycle H) {S T : Finset V}
    (hST : ∀ y ∈ T, y ∉ S) (hSize : 2 * S.card < n)
    (hRet : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ T) (hMin : ∀ x ∈ S, 3 ≤ H.degree x)
    (hHigh : ∃ x ∈ S, 3 < H.degree x) :
    S.card + shoreExcess H S + 2 ≤ T.card + ∑ y : ↥T, (degIn H S y.1 - 3) := by
  classical
  let N (y : ↥T) : Finset ↥S := Finset.univ.filter fun x => H.Adj x.1 y.1
  let B : Finset ↥S := Finset.univ.filter fun x => 3 < H.degree x.1
  have hxval (x : ↥S) : incidenceValence N x = H.degree x.1 := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ hz => Subtype.ext hz)
      (fun y hy => ?_)
    · simpa [N, incidenceValence] using (Finset.mem_filter.mp hy).2
    · have hxy := (H.mem_neighborFinset x.1 y).mp hy
      exact ⟨⟨y, hRet x.1 x.2 y hxy⟩, by simp [N, hxy], rfl⟩
  have hyval (y : ↥T) : (N y).card = degIn H S y.1 := by
    change (N y).card = (S.filter (H.Adj y.1)).card
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ?_)
    · have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨x.2, h.symm⟩
    · obtain ⟨hxS, hadj⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
  have hB : B.Nonempty := by
    obtain ⟨x, hx, hh⟩ := hHigh
    exact ⟨⟨x, hx⟩, by simp [B, hh]⟩
  have hchoose (y : ↥T) : ∃ Q ⊆ N y, Q.card = min 3 (N y).card :=
    Finset.exists_subset_card_eq (min_le_right 3 (N y).card)
  choose Q hQN hqcard using hchoose
  have hrank := shore_incidence_rank_bound hG hNo hST hSize N Q
    (fun y => (hqcard y).trans_le (min_le_left 3 _))
    (fun y x hx => (Finset.mem_filter.mp hx).2) B hB
    (fun x _ => by change 3 ≤ incidenceValence N x; rw [hxval]; exact hMin x.1 x.2)
  have hcover : (∑ y : ↥T, ((N y) \ (Q y)).card) = ∑ y : ↥T, (degIn H S y.1 - 3) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_sdiff_of_subset (hQN y), hqcard y, hyval y]
    omega
  have hexact : (∑ x : ↥B, incidenceValence N x.1) = 3 * B.card + shoreExcess H S := by
    simp only [hxval]
    have hs : (∑ x : ↥B, (H.degree x.1.1 - 3)) = shoreExcess H S := by
      rw [shoreExcess, ← Finset.sum_attach S (fun x => H.degree x - 3)]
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
        have hm := hMin x.1.1 x.1.2
        omega
      _ = (∑ _x : ↥B, (3 : ℕ)) + (∑ x : ↥B, (H.degree x.1.1 - 3)) :=
        Finset.sum_add_distrib
      _ = _ := by rw [hs]; simp [Nat.mul_comm]
  change (S.card - B.card) + (∑ x : ↥B, incidenceValence N x.1) ≤ _ at hrank
  rw [hexact, hcover] at hrank
  have hle := Finset.card_le_univ B
  rw [Fintype.card_coe] at hle
  have hp := Finset.card_pos.mpr hB
  omega

/-- A colour class away from a distinguished vertex. -/
def apexColourClass {V : Type*} [Fintype V] [DecidableEq V] (u : V) (c : V → Bool) (i : Bool) :
    Finset V := Finset.univ.filter fun v => v ≠ u ∧ c v = i

/-- If all contacts of a bipartizing apex are cubic, its smaller colour
class is in fact as large as the other. In the equality case none of
the omitted contacts can send an edge to a high-degree row. -/
theorem bipartizing_apex_smaller_class_rank_tight {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (hCubic : ∀ x, G.Adj u x → G.degree x = 3) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    (i : Bool) (hAB : (apexColourClass u c i).card ≤ (apexColourClass u c (!i)).card) :
    (apexColourClass u c i).card = (apexColourClass u c (!i)).card ∧
      shoreExcess G (apexColourClass u c i) + (apexCutGraph G u c i).degree u =
        shoreExcess G (apexColourClass u c (!i)) + (apexCutDropped G u c i).card ∧
      ∀ y ∈ apexColourClass u c (!i), 3 < G.degree y →
        ∀ x ∈ apexCutDropped G u c i, ¬ G.Adj x y := by
  classical
  let X := apexColourClass u c i
  let Y := apexColourClass u c (!i)
  let A := insert u X
  let F := apexCutDropped G u c i
  let S := insert u (X \ F)
  let J := apexCutGraph G u c i
  let d := apexCutColour u c i
  have huX : u ∉ X := by simp [X, apexColourClass]
  have hDis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ := (Finset.mem_filter.mp hx).2.2
    have h₂ := (Finset.mem_filter.mp hy).2.2
    cases hi : i <;> simp_all
  have hUnion : X ∪ Y = Finset.univ.erase u := by
    ext v
    by_cases hv : v = u
    · subst v
      simp [X, Y, apexColourClass]
    · cases hi : i <;> cases hd : c v <;> simp [X, Y, apexColourClass, hv, hi, hd]
  have hParts : X.card + Y.card + 1 = n := by
    rw [← Finset.card_union_of_disjoint hDis, hUnion,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have h := hG.1.1
    omega
  have hFSub : F ⊆ X := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset u x |>.mp h1).ne.symm, h2⟩
  have hNotF (y) (hy : y ∈ Y) : y ∉ F :=
    fun hf => (Finset.disjoint_left.mp hDis) (hFSub hf) hy
  have hF4 : 4 ≤ F.card := bipartizing_apex_each_colour_ge_four hG u c hc i
  have hSCard : S.card + F.card = X.card + 1 := by
    have hnc : u ∉ X \ F := fun h => huX (Finset.mem_sdiff.mp h).1
    rw [show S.card = (X \ F).card + 1 from Finset.card_insert_of_notMem hnc,
      Finset.card_sdiff_of_subset hFSub]
    have hle := Finset.card_le_card hFSub
    omega
  have hdeg (v : Fin n) : J.degree v +
      (if v = u then F.card else if v ∈ F then 1 else 0) = G.degree v :=
    apexCutGraph_degree_add_dropped G u c i hc v
  have hU : 4 ≤ J.degree u := by
    have h4 := bipartizing_apex_each_colour_ge_four hG u c hc (!i)
    have hSum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u) (p := fun v => c v = i)
    have he : ((G.neighborFinset u).filter fun v => ¬ c v = i) = apexCutDropped G u c (!i) := by
      ext v
      cases hi : i <;> cases hv : c v <;> simp [apexCutDropped, hv]
    rw [he, G.card_neighborFinset_eq_degree] at hSum
    have hj := hdeg u
    change F.card + _ = _ at hSum
    rw [ite_eq_left rfl] at hj
    omega
  have hA (v : Fin n) : v ∈ A ↔ d v = i := by
    by_cases hv : v = u
    · subst v
      simp [A, d, apexCutColour]
    · simp [A, X, apexColourClass, d, apexCutColour, hv]
  have hY (v : Fin n) : v ∈ Y ↔ d v ≠ i := by
    by_cases hv : v = u
    · subst v
      simp [Y, apexColourClass, d, apexCutColour]
    · cases hi : i <;> cases hvC : c v <;> simp [Y, apexColourClass, d, apexCutColour, hv, hi, hvC]
  have hb : J.IsBipartiteWith (A : Set (Fin n)) (Y : Set (Fin n)) := by
    constructor
    · exact Set.disjoint_left.mpr fun x hx hy => (hY x).mp hy ((hA x).mp hx)
    · intro a b hadj
      have hne : d a ≠ d b := hadj.2
      by_cases ha : d a = i
      · exact Or.inl ⟨(hA a).mpr ha, (hY b).mpr fun he => hne (ha.trans he.symm)⟩
      · have he : d b = i := by cases hi : i <;> cases hda : d a <;> cases hdb : d b <;> simp_all
        exact Or.inr ⟨(hY a).mpr ha, (hA b).mpr he⟩
  have hDegY (y) (hy : y ∈ Y) : J.degree y = G.degree y := by
    have hne : y ≠ u := (Finset.mem_filter.mp hy).2.1
    simpa only [hne, ite_false, hNotF y hy, add_zero] using hdeg y
  have hExY : shoreExcess J Y = shoreExcess G Y :=
    Finset.sum_congr rfl fun y hy => by rw [hDegY y hy]
  have hSumY : (∑ y ∈ Y, J.degree y) = 3 * Y.card + shoreExcess G Y := by
    rw [shoreExcess, show 3 * Y.card = ∑ _y ∈ Y, (3 : ℕ) from by simp [Nat.mul_comm],
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    rw [hDegY y hy]
    have hmin := hG.1.2.1 y
    omega
  have hSumX : (∑ x ∈ X, J.degree x) + F.card = 3 * X.card + shoreExcess G X := by
    have hf : X.filter (· ∈ F) = F := by
      ext x
      exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨hFSub hx, hx⟩⟩
    conv_lhs => rw [← hf, Finset.card_filter, ← Finset.sum_add_distrib]
    rw [shoreExcess, show 3 * X.card = ∑ _x ∈ X, (3 : ℕ) from by simp [Nat.mul_comm],
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ u := (Finset.mem_filter.mp hx).2.1
    have hmin := hG.1.2.1 x
    simpa only [hne, ite_false, Nat.add_sub_of_le hmin] using hdeg x
  have hBal : 3 * X.card + shoreExcess G X + J.degree u =
      3 * Y.card + shoreExcess G Y + F.card := by
    have hh := J.isBipartiteWith_sum_degrees_eq (s := A) (t := Y) hb
    change (∑ x ∈ insert u X, J.degree x) = _ at hh
    rw [Finset.sum_insert huX, hSumY] at hh
    omega
  have hExS : shoreExcess J S = (J.degree u - 3) + shoreExcess G X := by
    rw [show shoreExcess J S = ∑ v ∈ insert u (X \ F), (J.degree v - 3) from rfl,
      Finset.sum_insert (fun h => huX (Finset.mem_sdiff.mp h).1)]
    congr 1
    calc
      (∑ v ∈ X \ F, (J.degree v - 3)) = ∑ v ∈ X \ F, (G.degree v - 3) := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨hvX, hvF⟩ := Finset.mem_sdiff.mp hv
        have hvu : v ≠ u := (Finset.mem_filter.mp hvX).2.1
        have he : J.degree v = G.degree v := by simpa only [hvu, hvF, ite_false, add_zero] using hdeg v
        rw [he]
      _ = shoreExcess G X := by
        apply Finset.sum_subset Finset.sdiff_subset
        intro v hvX hvOut
        have hvF : v ∈ F := by by_contra h; exact hvOut (Finset.mem_sdiff.mpr ⟨hvX, h⟩)
        have hvA : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_filter.mp hvF).1
        simp [hCubic v hvA]
  have hSA : S ⊆ A := Finset.insert_subset_insert u Finset.sdiff_subset
  have hSize : 2 * S.card < n := by
    change X.card ≤ Y.card at hAB
    omega
  obtain ⟨G', iG', hLex⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  have hRank := high_branch_actual_row_excess_bound (H := J) hLex
    (apexCutGraph_no_powerOfTwoCycle hG.1.2.2 u c i)
    (S := S) (T := Y)
    (fun y hy hs => Set.disjoint_left.mp hb.disjoint (hSA hs) hy) hSize
    (fun x hx y hy => hb.mem_of_mem_adj (hSA hx) hy)
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hX
      · exact (by omega : 3 ≤ J.degree x)
      · obtain ⟨hX, hF⟩ := Finset.mem_sdiff.mp hX
        have hxU : x ≠ u := (Finset.mem_filter.mp hX).2.1
        have he : J.degree x = G.degree x := by simpa only [hxU, hF, ite_false, add_zero] using hdeg x
        rw [he]
        exact hG.1.2.1 x)
    ⟨u, Finset.mem_insert_self u (X \ F), by omega⟩
  change S.card + shoreExcess J S + 2 ≤ Y.card + ∑ y : ↥Y, (degIn J S y.1 - 3) at hRank
  have hRows (y : ↥Y) : degIn J S y.1 - 3 ≤ J.degree y.1 - 3 := by
    have he := degIn_complement_add_inside J S y.1
    omega
  have hRowsFull : (∑ y : ↥Y, (J.degree y.1 - 3)) = shoreExcess G Y := by
    exact (Finset.sum_attach Y (fun y => J.degree y - 3)).trans hExY
  have hRowsLe : (∑ y : ↥Y, (degIn J S y.1 - 3)) ≤ shoreExcess G Y := by
    rw [← hRowsFull]
    exact Finset.sum_le_sum fun y _ => hRows y
  have hEQ : X.card = Y.card := by change X.card ≤ Y.card at hAB; omega
  refine ⟨hEQ, ?_, fun y hy hyHigh x hx hxy => ?_⟩
  · change shoreExcess G X + J.degree u = shoreExcess G Y + F.card
    omega
  have hxU : x ≠ u := (Finset.mem_filter.mp (hFSub hx)).2.1
  have hyU : y ≠ u := (Finset.mem_filter.mp hy).2.1
  have hj : J.Adj y x := by
    change G.Adj y x ∧ d y ≠ d x
    exact ⟨hxy.symm, by simpa [d, apexCutColour, hxU, hyU] using hc y x hyU hxU hxy.symm⟩
  have hxS : x ∉ S := by
    change x ∈ F at hx
    simp [S, hxU, hx]
  have hOut : 0 < degIn J (Finset.univ \ S) y := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨by simp [hxS], hj⟩⟩
  have hStrict : degIn J S y - 3 < J.degree y - 3 := by
    have he := degIn_complement_add_inside J S y
    have hhy := hDegY y hy
    omega
  have hsumStrict : (∑ z : ↥Y, (degIn J S z.1 - 3)) < shoreExcess G Y := by
    rw [← hRowsFull]
    exact Finset.sum_lt_sum (fun z _ => hRows z)
      ⟨⟨y, hy⟩, Finset.mem_univ _, hStrict⟩
  omega

/-- Either colour gives the tight rank identity. -/
theorem bipartizing_apex_rank_tight_of_cubic_contacts {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (hCubic : ∀ x, G.Adj u x → G.degree x = 3) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) (i : Bool) :
    (apexColourClass u c i).card = (apexColourClass u c (!i)).card ∧
    shoreExcess G (apexColourClass u c i) + (apexCutGraph G u c i).degree u =
      shoreExcess G (apexColourClass u c (!i)) + (apexCutDropped G u c i).card ∧
    ∀ y ∈ apexColourClass u c (!i), 3 < G.degree y →
      ∀ x ∈ apexCutDropped G u c i, ¬ G.Adj x y := by
  by_cases he : (apexColourClass u c i).card ≤ (apexColourClass u c (!i)).card
  · exact bipartizing_apex_smaller_class_rank_tight hG u hCubic c hc i he
  · have he' : (apexColourClass u c (!i)).card ≤ (apexColourClass u c (!(!i))).card := by
      simpa only [Bool.not_not] using le_of_lt (Nat.lt_of_not_ge he)
    have heq := (bipartizing_apex_smaller_class_rank_tight hG u hCubic c hc (!i) he').1
    rw [Bool.not_not] at heq
    exact bipartizing_apex_smaller_class_rank_tight hG u hCubic c hc i heq.ge

private theorem delete_edge_degrees {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {u v : Fin n} (huv : K.Adj u v) :
    let L := K.deleteEdges ({s(u, v)} : Set (Sym2 (Fin n)))
    L.degree u = K.degree u - 1 ∧ L.degree v = K.degree v - 1 ∧
      ∀ z, z ≠ u → z ≠ v → L.degree z = K.degree z := by
  classical
  intro L
  have hNu : L.neighborFinset u = (K.neighborFinset u).erase v := by
    ext w
    rw [L.mem_neighborFinset, Finset.mem_erase, K.mem_neighborFinset]
    change (K.deleteEdges ({s(u, v)} : Set (Sym2 (Fin n)))).Adj u w ↔ _
    rw [SimpleGraph.deleteEdges_adj]
    simp [huv.ne, and_comm]
  have hNv : L.neighborFinset v = (K.neighborFinset v).erase u := by
    ext w
    rw [L.mem_neighborFinset, Finset.mem_erase, K.mem_neighborFinset]
    change (K.deleteEdges ({s(u, v)} : Set (Sym2 (Fin n)))).Adj v w ↔ _
    rw [SimpleGraph.deleteEdges_adj]
    simp [huv.ne.symm, and_comm]
  refine ⟨?_, ?_, fun z hzu hzv => ?_⟩
  · rw [← L.card_neighborFinset_eq_degree, hNu,
      Finset.card_erase_of_mem ((K.mem_neighborFinset u v).mpr huv), K.card_neighborFinset_eq_degree]
  · rw [← L.card_neighborFinset_eq_degree, hNv,
      Finset.card_erase_of_mem ((K.mem_neighborFinset v u).mpr huv.symm), K.card_neighborFinset_eq_degree]
  · have he : L.neighborFinset z = K.neighborFinset z := by
      ext w
      rw [L.mem_neighborFinset, K.mem_neighborFinset]
      change (K.deleteEdges ({s(u, v)} : Set (Sym2 (Fin n)))).Adj z w ↔ _
      rw [SimpleGraph.deleteEdges_adj]
      simp [hzu, hzv]
    rw [← L.card_neighborFinset_eq_degree, he, K.card_neighborFinset_eq_degree]

/-- A bipartizing apex of an unrestricted order-minimum counterexample
has equal colour classes away from it, without assuming cubic contacts
in the original graph. Choose a spanning subgraph minimizing the degree
of the same apex: deleting an incidence with a high contact would
otherwise be possible. This does not change the colour classes. -/
theorem vertex_minimum_bipartizing_apex_balanced_classes {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) (i : Bool) :
    (apexColourClass u c i).card = (apexColourClass u c (!i)).card := by
  classical
  let P (m : ℕ) :=
    ∃ (K : SimpleGraph (Fin n)) (iK : DecidableRel K.Adj),
      let _ : DecidableRel K.Adj := iK
      K ≤ G ∧ (∀ v, 3 ≤ K.degree v) ∧ K.degree u = m
  have hEx : ∃ m, P m := ⟨G.degree u, G, inferInstance, le_rfl, hG.1.2.1, rfl⟩
  obtain ⟨K, iK, hKG, hDeg, hD⟩ := Nat.find_spec hEx
  let _ : DecidableRel K.Adj := iK
  have hNo : ¬ HasPowerOfTwoCycle K := by
    rintro ⟨v, p, k, hp, hk, hl⟩
    exact hG.1.2.2 ⟨v, p.mapLe hKG, k, hp.mapLe hKG, hk, by simpa using hl⟩
  have hK : IsVertexMinimalErdosGyarfasCounterexample K :=
    ⟨⟨hG.1.1, hDeg, hNo⟩, hG.2⟩
  have hcK (x y : Fin n) (hx : x ≠ u) (hy : y ≠ u) (he : K.Adj x y) : c x ≠ c y :=
    hc x y hx hy (hKG he)
  have hu8 := bipartizing_vertex_degree_ge_eight hK u c hcK
  have hCubic (v : Fin n) (huv : K.Adj u v) : K.degree v = 3 := by
    have hmin := hDeg v
    by_contra hne
    let L := K.deleteEdges ({s(u, v)} : Set (Sym2 (Fin n)))
    have ⟨hU, hV, hRest⟩ := delete_edge_degrees K huv
    change L.degree u = K.degree u - 1 at hU
    change L.degree v = K.degree v - 1 at hV
    have hMinL (z : Fin n) : 3 ≤ L.degree z := by
      by_cases hzu : z = u
      · subst z
        omega
      · by_cases hzv : z = v
        · subst z
          omega
        · have hz := hDeg z
          rw [hRest z hzu hzv]
          exact hz
    have hLt : L.degree u < Nat.find hEx := by omega
    exact Nat.find_min hEx hLt ⟨L, inferInstance, (K.deleteEdges_le _).trans hKG, hMinL, rfl⟩
  exact (bipartizing_apex_rank_tight_of_cubic_contacts hK u hCubic c hcK i).1

/-- Any unrestricted vertex-minimum counterexample that becomes bipartite
by removing one vertex has odd order. -/
theorem vertex_minimum_bipartizing_apex_order_odd {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) :
    Odd n := by
  classical
  let X := apexColourClass u c false
  let Y := apexColourClass u c true
  have hE : X.card = Y.card := vertex_minimum_bipartizing_apex_balanced_classes hG u c hc false
  have hDis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    have h₁ := (Finset.mem_filter.mp hx).2.2
    have h₂ := (Finset.mem_filter.mp hy).2.2
    simp_all
  have hUnion : X ∪ Y = Finset.univ.erase u := by
    ext v
    by_cases hv : v = u
    · subst v
      simp [X, Y, apexColourClass]
    · cases hvC : c v <;> simp [X, Y, apexColourClass, hv, hvC]
  have hParts : X.card + Y.card + 1 = n := by
    rw [← Finset.card_union_of_disjoint hDis, hUnion,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have h := hG.1.1
    omega
  exact ⟨X.card, by omega⟩

/-- If the bipartizing apex is the only high-degree vertex, its degree
is even and at least ten. -/
theorem unique_high_bipartizing_apex_even_degree_ge_ten {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (hCubic : ∀ x ≠ u, G.degree x = 3) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) :
    Even (G.degree u) ∧ 10 ≤ G.degree u := by
  classical
  have hs (i) : shoreExcess G (apexColourClass u c i) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [hCubic x (Finset.mem_filter.mp hx).2.1]
  have hC (x) (hx : G.Adj u x) := hCubic x hx.ne.symm
  have hBal := (bipartizing_apex_rank_tight_of_cubic_contacts hG u hC c hc false).2.1
  rw [hs, hs, zero_add, zero_add] at hBal
  have he := apexCutGraph_degree_add_dropped G u c false hc u
  rw [ite_eq_left rfl, hBal] at he
  have h9 := unique_high_bipartizing_vertex_degree_ge_nine hG u hCubic c hc
  exact ⟨⟨_, he.symm⟩, by omega⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
