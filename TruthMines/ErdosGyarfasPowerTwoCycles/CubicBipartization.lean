import TruthMines.ErdosGyarfasPowerTwoCycles.BipartiteShoreTheorem

/-! A cubic vertex-minimum counterexample loses at least four edges in
every bipartite spanning subgraph. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- The spanning bipartite subgraph obtained by keeping all edges across a
given two-colouring. -/
def spanningColourCut {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v ≠ c w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (spanningColourCut G c).Adj :=
  fun v w => inferInstanceAs (Decidable (G.Adj v w ∧ c v ≠ c w))

private theorem degree_spanningColourCut_add_internal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) :
    (spanningColourCut G c).degree v + degIn G (Finset.univ.filter fun w => c w = c v) v =
      G.degree v := by
  let J := spanningColourCut G c
  have e₁ : J.neighborFinset v = (G.neighborFinset v).filter (fun w => c w ≠ c v) := by
    ext w
    rw [J.mem_neighborFinset, Finset.mem_filter, G.mem_neighborFinset]
    exact and_congr_right fun _ => ne_comm
  have e₂ : (Finset.univ.filter fun w => c w = c v).filter (G.Adj v) =
      (G.neighborFinset v).filter (fun w => c w = c v) := by
    ext w
    simp [G.mem_neighborFinset, and_comm]
  change J.degree v + _ = _
  rw [← J.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, degIn, e₁, e₂, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun w => c w = c v)

/-- Deleting at most three edges cannot make a cubic counterexample of
minimum order among all counterexamples bipartite. The bound refers to
any bipartite spanning subgraph, not just a maximum cut. -/
theorem vertex_minimum_cubic_bipartization_at_least_four
    {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G) (hCubic : ∀ v, G.degree v = 3)
    {K : SimpleGraph (Fin n)} [DecidableRel K.Adj] (hKG : K ≤ G)
    (c : Fin n → Bool) (hc : ∀ v w, K.Adj v w → c v ≠ c w) :
    K.edgeFinset.card + 4 ≤ G.edgeFinset.card := by
  classical
  let J := spanningColourCut G c
  let S (i : Bool) := Finset.univ.filter fun v => c v = i
  have hKJ : K ≤ J := fun _ _ h => ⟨hKG h, hc _ _ h⟩
  have hJle : J ≤ G := fun _ _ h => h.1
  have hBelow : K.edgeFinset.card ≤ J.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hKJ)
  suffices h : J.edgeFinset.card + 4 ≤ G.edgeFinset.card by omega
  by_contra! hSmall
  have hJdeg (v : Fin n) : J.degree v + degIn G (S (c v)) v = 3 := by
    rw [← hCubic v]
    exact degree_spanningColourCut_add_internal G c v
  have hSub (v : Fin n) : J.degree v ≤ 3 := by have h := hJdeg v; omega
  have hJNo : ¬ HasPowerOfTwoCycle J := by
    rintro ⟨v, p, k, hp, hk, hl⟩
    let f := SimpleGraph.Hom.ofLE hJle
    exact hG.1.2.2 ⟨v, p.map f, k, hp.map (fun _ _ h => h), hk, by simpa using hl⟩
  have hBi : J.IsBipartiteWith (S false : Set (Fin n)) (S true : Set (Fin n)) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro v h₁ h₂
      have eq := ((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2
      contradiction
    · intro a b h
      have hne : c a ≠ c b := h.2
      cases ea : c a <;> cases eb : c b <;> simp_all [S]
  have hOn (i : Bool) :
      (∑ v ∈ S i, J.degree v) + twiceEdgesIn G (S i) = 3 * (S i).card := by
    rw [twiceEdgesIn, ← Finset.sum_add_distrib, Nat.mul_comm 3, ← Finset.sum_const_nat]
    intro v hv
    have he : c v = i := (Finset.mem_filter.mp hv).2
    simpa only [he] using hJdeg v
  have hLoss (i : Bool) : (∑ v ∈ S i, (3 - J.degree v)) = twiceEdgesIn G (S i) := by
    apply Finset.sum_congr rfl
    intro v hv
    have he : c v = i := (Finset.mem_filter.mp hv).2
    have hj := hJdeg v
    rw [he] at hj
    omega
  have hPart : S false ∪ S true = Finset.univ := by
    ext v
    cases hv : c v <;> simp [S, hv]
  have hSplit : subcubicDeficit J = twiceEdgesIn G (S false) + twiceEdgesIn G (S true) := by
    rw [subcubicDeficit, ← hPart, Finset.sum_union (Finset.disjoint_left.mpr (Set.disjoint_left.mp hBi.disjoint)), hLoss, hLoss]
  have hGsum : 2 * G.edgeFinset.card = 3 * n := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hCubic, Nat.mul_comm]
  have hJsum : 2 * J.edgeFinset.card + subcubicDeficit J = 3 * n := by
    rw [← J.sum_degrees_eq_twice_card_edges, subcubicDeficit, ← Finset.sum_add_distrib]
    have hsum : ∀ v, J.degree v + (3 - J.degree v) = 3 := fun v => by have h := hSub v; omega
    simp [hsum, Nat.mul_comm]
  have hSumSides := J.isBipartiteWith_sum_degrees_eq (s := S false) (t := S true) hBi
  have hSumX := hOn false
  have hSumY := hOn true
  obtain ⟨a, ha⟩ := twiceEdgesIn_even G (S false)
  obtain ⟨b, hb⟩ := twiceEdgesIn_even G (S true)
  have hProf : subcubicDeficit J ≤ 5 ∨
      (subcubicDeficit J ≤ 6 ∧ (twiceEdgesIn G (S false) = 0 ∨ twiceEdgesIn G (S true) = 0)) := by
    omega
  have hDef : subcubicDeficit J ≤ 5 ∨
      (subcubicDeficit J ≤ 6 ∧ ∃ i, ∀ v, J.degree v < 3 → c v = i) := by
    rcases hProf with h | ⟨h, ha0 | hb0⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, true, fun v hv => ?_⟩
      by_contra hne
      have hcol : c v = false := by cases e : c v <;> simp_all
      have hvS : v ∈ S false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
      have hlo := Finset.single_le_sum (f := fun v => 3 - J.degree v)
        (fun _ _ => Nat.zero_le _) hvS
      rw [hLoss false, ha0] at hlo
      omega
    · refine Or.inr ⟨h, false, fun v hv => ?_⟩
      by_contra hne
      have hcol : c v = true := by cases e : c v <;> simp_all
      have hvS : v ∈ S true := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
      have hlo := Finset.single_le_sum (f := fun v => 3 - J.degree v)
        (fun _ _ => Nat.zero_le _) hvS
      rw [hLoss true, hb0] at hlo
      omega
  have hForest := vertex_minimum_excludes_subcubic_bipartite_small_deficit hG (by simp)
    hJNo hSub c (fun _ _ h => h.2) hDef
  let : Nonempty (Fin n) := ⟨⟨0, hG.1.1⟩⟩
  have hNo4 : ¬ Has4Cycle G := fun h => hG.1.2.2 (has4Cycle_imp_hasPowerOfTwoCycle h)
  have hTen := c4Free_minDegree_3_card_ge_10 hNo4 hG.1.2.1
  have hEdges := acyclic_edges_add_one_le_card J hForest
  simp only [Fintype.card_fin] at hTen hEdges
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
