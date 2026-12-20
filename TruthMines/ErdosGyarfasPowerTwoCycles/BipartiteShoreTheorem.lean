import TruthMines.ErdosGyarfasPowerTwoCycles.SubcubicShoreDescent

/-! Close the complete subcubic shore target by strict-order descent. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

universe u

/-- If the auxiliary order is m and the unrestricted minimum counterexample
order is n, then 2m + 6 < 3n rules out a cyclic dyadic-free bipartite subcubic
graph with at most five total deficits, or at most six on one side. -/
theorem vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order
    {n : ℕ} {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : 2 * Fintype.card V + 6 < 3 * n) (hno : ¬ HasPowerOfTwoCycle H)
    (hSub : ∀ v, H.degree v ≤ 3) (c : V → Bool)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (hq : subcubicDeficit H ≤ 5 ∨
      (subcubicDeficit H ≤ 6 ∧ ∃ j, ∀ v, H.degree v < 3 → c v = j)) :
    H.IsAcyclic := by
  classical
  intro v p hp
  let P (m : ℕ) := ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj)
      (d : W → Bool),
    Fintype.card W = m ∧ 2 * m + 6 < 3 * n ∧ ¬ HasPowerOfTwoCycle K ∧ (∀ v, K.degree v ≤ 3) ∧
      (∀ x y, K.Adj x y → d x ≠ d y) ∧
      (subcubicDeficit K ≤ 5 ∨
        (subcubicDeficit K ≤ 6 ∧ ∃ j, ∀ v, K.degree v < 3 → d v = j)) ∧
      ∃ (x : W) (r : K.Walk x x), r.IsCycle
  have hP : ∃ m, P m :=
    ⟨_, V, inferInstance, H, inferInstance, c, rfl, hcard, hno, hSub, hc, hq, v, p, hp⟩
  obtain ⟨W, iW, K, iK, d, hW, hBound, hNo, hMax, hBi, hD, x, q, hCycle⟩ := Nat.find_spec hP
  let _ : Fintype W := iW
  let _ : DecidableRel K.Adj := iK
  have hD6 : subcubicDeficit K ≤ 6 := hD.elim (fun h => h.trans (by decide)) And.left
  have hMin (y : W) : 2 ≤ K.degree y := by
    by_contra! hlt
    let S : Finset W := Finset.univ.erase y
    let J := K.induce (S : Set W)
    have hs (z : W) (hz : z ∈ q.support) : z ∈ (S : Set W) := by
      have hn : z ≠ y := by
        intro he
        subst z
        exact (not_lt_of_ge (degree_ge_two_on_cycle hCycle hz)) hlt
      simp [S, hn]
    let q' := q.induce (S : Set W) hs
    let f := (SimpleGraph.Embedding.induce (G := K) (S : Set W)).toHom
    have he : q'.map f = q := SimpleGraph.Walk.map_induce q hs
    have hCycle' : q'.IsCycle := SimpleGraph.Walk.IsCycle.of_map (f := f) (he.symm ▸ hCycle)
    have hSCard : Fintype.card ↥(S : Set W) = Fintype.card W - 1 := by
      rw [← Set.toFinset_card, Finset.toFinset_coe,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    let : Nonempty W := ⟨x⟩
    have hPos : 0 < Fintype.card W := Fintype.card_pos
    have hSmaller : Fintype.card ↥(S : Set W) < Nat.find hP := by omega
    have hSSub (z : ↥(S : Set W)) : J.degree z ≤ 3 := by
      have he : J.degree z + (if K.Adj z.1 y then 1 else 0) = K.degree z.1 :=
        degree_induce_erase_one K y z
      have hh := hMax z.1
      omega
    have hSJ : subcubicDeficit J < subcubicDeficit K :=
      subcubicDeficit_induce_erase_low_lt K y (by omega)
    exact Nat.find_min hP hSmaller
      ⟨↥(S : Set W), inferInstance, J, inferInstance, (fun z => d z.1), rfl, by omega,
        no_powerOfTwoCycle_induce hNo, hSSub, (fun a b hab => hBi a.1 b.1 hab),
        Or.inl (by omega), _, q', hCycle'⟩
  obtain ⟨G', iG', hLex⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  obtain ⟨Z, iZ, J, iJ, e, hSmaller, hNoJ, hBiJ, hMaxJ, hDJ, y, r, hCycJ⟩ :=
    exists_smaller_subcubic_cyclic_shore hLex (by omega) ⟨x⟩ hNo hMin hMax d hBi hD
  let _ : Fintype Z := iZ
  let _ : DecidableRel J.Adj := iJ
  exact Nat.find_min hP (hW ▸ hSmaller)
    ⟨Z, iZ, J, iJ, e, rfl, by omega, hNoJ, hMaxJ, hBiJ, Or.inl (by omega), y, r, hCycJ⟩

/-- In particular the auxiliary graph may have the vertex-minimum order
or less, without requiring an embedding into the counterexample. -/
theorem vertex_minimum_excludes_subcubic_bipartite_small_deficit
    {n : ℕ} {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V ≤ n) (hno : ¬ HasPowerOfTwoCycle H)
    (hSub : ∀ v, H.degree v ≤ 3) (c : V → Bool)
    (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (hq : subcubicDeficit H ≤ 5 ∨
      (subcubicDeficit H ≤ 6 ∧ ∃ j, ∀ v, H.degree v < 3 → c v = j)) :
    H.IsAcyclic := by
  let : Nonempty (Fin n) := ⟨⟨0, hG.1.1⟩⟩
  have hNo4 : ¬ Has4Cycle Gmin := fun h => hG.1.2.2 (has4Cycle_imp_hasPowerOfTwoCycle h)
  have hn := c4Free_minDegree_3_card_ge_10 hNo4 hG.1.2.1
  rw [Fintype.card_fin] at hn
  exact vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order hG (by omega) hno hSub c hc hq

/-- The exact target stated in the early draft. -/
theorem bipartiteShoreTargetConjecture_proved : BipartiteShoreTargetConjecture := by
  intro n m G H iG iH hG hm f hf c hc hSub hDef v p
  let g : H →g G := { toFun := f, map_rel' := fun h => hf _ _ h }
  have hno : ¬ HasPowerOfTwoCycle H := by
    rintro ⟨x, q, k, hq, hk, hl⟩
    exact hG.1.2.2 ⟨f x, q.map g, k, hq.map f.injective, hk, by simpa using hl⟩
  exact vertex_minimum_excludes_subcubic_bipartite_small_deficit
    ⟨hG.1, hG.2.1⟩ (by simpa using hm.le) hno hSub c hc hDef p

end TruthMines.ErdosGyarfasPowerTwoCycles
