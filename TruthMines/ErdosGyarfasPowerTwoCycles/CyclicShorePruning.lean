import TruthMines.ErdosGyarfasPowerTwoCycles.ThreeDefectShore

/-!
# Remove leaves and isolated vertices without increasing the defect count
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

universe u

theorem degree_ge_two_on_cycle {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u : V} {p : H.Walk u u}
    (hp : p.IsCycle) {x : V} (hx : x ∈ p.support) : 2 ≤ H.degree x := by
  classical
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  have hs : H.Adj x q.snd := q.adj_snd hq.not_nil
  have ht : H.Adj x q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have htwo : ({q.snd, q.penultimate} : Finset V).card = 2 := by simp [hq.snd_ne_penultimate]
  rw [← H.card_neighborFinset_eq_degree, ← htwo]
  apply Finset.card_le_card
  intro y hy
  rw [H.mem_neighborFinset]
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy :
    y = q.snd ∨ y = q.penultimate) with rfl | rfl
  · exact hs
  · exact ht

/-- Removing one vertex of degree at most one cannot increase the number of
vertices of degree below three. -/
theorem degreeDefectCount_induce_erase_low {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (hx : H.degree x ≤ 1) :
    degreeDefectCount (H.induce ((Finset.univ.erase x : Finset V) : Set V)) ≤
      degreeDefectCount H := by
  classical
  let S : Finset V := Finset.univ.erase x
  let K := H.induce (S : Set V)
  let A : Finset ↥(S : Set V) := Finset.univ.filter fun y => K.degree y < 3
  let B : Finset V := Finset.univ.filter fun y => H.degree y < 3
  have hxB : x ∈ B := by simp [B]; omega
  let e : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  have hSub : A.map e ⊆ B.erase x ∪ H.neighborFinset x := by
    intro y hy
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hy
    change z.1 = y at he
    subst y
    by_cases ha : H.Adj z.1 x
    · exact Finset.mem_union.mpr (Or.inr ((H.mem_neighborFinset x z.1).mpr ha.symm))
    · have h := degree_induce_erase_one H x z
      have heq : K.degree z = H.degree z.1 := by simpa [ha, K] using h
      have hl : K.degree z < 3 := (Finset.mem_filter.mp hz).2
      have hzx : z.1 ≠ x := by simpa [S] using z.2
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
        ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← heq]⟩⟩))
  change A.card ≤ B.card
  calc
    _ = (A.map e).card := (Finset.card_map e).symm
    _ ≤ (B.erase x ∪ H.neighborFinset x).card := Finset.card_le_card hSub
    _ ≤ (B.erase x).card + (H.neighborFinset x).card := Finset.card_union_le _ _
    _ ≤ _ := by
      rw [Finset.card_erase_of_mem hxB, H.card_neighborFinset_eq_degree]
      have hb := Finset.card_pos.mpr ⟨x, hxB⟩
      omega

/-- A dyadic-free two-colourable graph of at most the unrestricted minimum
counterexample order cannot have a cycle and at most three vertices of
degree below three. The degrees above three are unrestricted. -/
theorem no_cyclic_bipartite_shore_three_defects {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hno : ¬ HasPowerOfTwoCycle H)
    (hq : degreeDefectCount H ≤ 3) (c : V → Bool)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) (v : V) (p : H.Walk v v) :
    ¬ p.IsCycle := by
  classical
  intro hp
  let P (m : ℕ) := ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj)
      (d : W → Bool),
    Fintype.card W = m ∧ m ≤ n ∧ ¬ HasPowerOfTwoCycle K ∧
      degreeDefectCount K ≤ 3 ∧ (∀ x y, K.Adj x y → d x ≠ d y) ∧
      ∃ (x : W) (q : K.Walk x x), q.IsCycle
  have hP : ∃ m, P m :=
    ⟨Fintype.card V, V, inferInstance, H, inferInstance, c, rfl, hcard, hno, hq, hc, v, p, hp⟩
  obtain ⟨W, iW, K, iK, d, hW, hBound, hNo, hD, hd, x, q, hqCycle⟩ := Nat.find_spec hP
  let _ : Fintype W := iW
  let _ : DecidableRel K.Adj := iK
  let : Nonempty W := ⟨x⟩
  have hMin (y : W) : 2 ≤ K.degree y := by
    by_contra! hlt
    let S : Finset W := Finset.univ.erase y
    let J := K.induce (S : Set W)
    have hs (z : W) (hz : z ∈ q.support) : z ∈ (S : Set W) := by
      have hne : z ≠ y := by
        intro he
        subst z
        have hh := degree_ge_two_on_cycle hqCycle hz
        omega
      simp [S, hne]
    let q' := q.induce (S : Set W) hs
    let f := (SimpleGraph.Embedding.induce (G := K) (S : Set W)).toHom
    have he : q'.map f = q := SimpleGraph.Walk.map_induce q hs
    have hCycle' : q'.IsCycle := SimpleGraph.Walk.IsCycle.of_map (f := f) (he.symm ▸ hqCycle)
    have hSCard : Fintype.card ↥(S : Set W) = Fintype.card W - 1 := by
      rw [← Set.toFinset_card, Finset.toFinset_coe,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hPos : 0 < Fintype.card W := Fintype.card_pos
    have hsmaller : Fintype.card ↥(S : Set W) < Nat.find hP := by omega
    refine Nat.find_min hP hsmaller
      ⟨↥(S : Set W), inferInstance, J, inferInstance, (fun z => d z.1),
        rfl, by omega, no_powerOfTwoCycle_induce hNo, ?_, (fun a b he => hd a.1 b.1 he),
        _, q', hCycle'⟩
    exact (degreeDefectCount_induce_erase_low K y (by omega)).trans hD
  let X : Finset W := Finset.univ.filter fun y => d y = false
  let Y : Finset W := Finset.univ.filter fun y => d y = true
  have hPart : K.IsBipartiteWith (X : Set W) (Y : Set W) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro y hy hyy
      simp [X, Y] at hy hyy
      simp_all
    · intro a b he
      have hh := hd a b he
      cases ha : d a <;> cases hb : d b <;> simp_all [X, Y]
  exact no_bipartite_min_degree_two_three_defects hG (by omega) hMin hNo hD hPart

/-- The arbitrary-degree three-defect obstruction needs only vertex-minimality
and no embedding of the shore into the original counterexample. -/
theorem vertex_minimum_excludes_cyclic_bipartite_shore_three_defects
    {n : ℕ} {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hno : ¬ HasPowerOfTwoCycle H)
    (hq : degreeDefectCount H ≤ 3) (c : V → Bool)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y) (v : V) (p : H.Walk v v) :
    ¬ p.IsCycle := by
  obtain ⟨_, _, h⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  exact no_cyclic_bipartite_shore_three_defects h hcard hno hq c hc v p

end TruthMines.ErdosGyarfasPowerTwoCycles
