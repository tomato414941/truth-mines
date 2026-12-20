import TruthMines.ErdosGyarfasPowerTwoCycles.CyclicShorePruning

/-!
# Any bipartizing vertex of an unrestricted minimum counterexample has degree at least eight
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

/-- If deleting one vertex of a vertex-minimum counterexample makes it
two-colourable, that vertex has degree at least eight. All other degrees
may be arbitrary. -/
theorem bipartizing_vertex_degree_ge_eight {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ a b, a ≠ u → b ≠ u → G.Adj a b → c a ≠ c b) :
    8 ≤ G.degree u := by
  classical
  by_contra! hlt
  obtain ⟨L, iL, hL⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel L.Adj := iL
  let N := G.neighborFinset u
  let bad (i : Bool) := N.filter fun v => c v = i
  have hpart : (bad false).card + (bad true).card = G.degree u := by
    have h := Finset.card_filter_add_card_filter_not (s := N) (p := fun v => c v = false)
    have he : (N.filter fun v => ¬ c v = false) = bad true := by
      ext v
      cases hv : c v <;> simp [bad, hv]
    rw [he, G.card_neighborFinset_eq_degree] at h
    exact h
  obtain ⟨i, hi⟩ : ∃ i : Bool, 2 * (bad i).card ≤ G.degree u := by
    by_cases h : (bad false).card ≤ (bad true).card
    · exact ⟨false, by omega⟩
    · exact ⟨true, by omega⟩
  let d (v : Fin n) := if v = u then i else c v
  let K : SimpleGraph (Fin n) := {
    Adj v w := G.Adj v w ∧ d v ≠ d w
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  let _ : DecidableRel K.Adj := fun v w =>
    inferInstanceAs (Decidable (G.Adj v w ∧ d v ≠ d w))
  have hsub : K ≤ G := fun _ _ h => h.1
  have hno : ¬ HasPowerOfTwoCycle K := by
    rintro ⟨v, p, k, hp, hk, hlen⟩
    exact hG.1.2.2 ⟨v, p.mapLe hsub, k, hp.mapLe hsub, hk, by simpa using hlen⟩
  have huDegree : K.degree u + (bad i).card = G.degree u := by
    have he : K.neighborFinset u = N.filter (fun v => c v ≠ i) := by
      ext v
      rw [K.mem_neighborFinset, Finset.mem_filter]
      change (G.Adj u v ∧ d u ≠ d v) ↔ v ∈ G.neighborFinset u ∧ c v ≠ i
      rw [G.mem_neighborFinset]
      by_cases hv : v = u
      · subst v
        simp
      · simp [d, hv, ne_comm]
    rw [← K.card_neighborFinset_eq_degree, he, ← G.card_neighborFinset_eq_degree]
    rw [Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := N) (p := fun v => c v = i)
  have hconst (v : Fin n) (hv : v ≠ u) {w : Fin n} (hw : w ≠ u) (ha : G.Adj v w) :
      K.Adj v w := ⟨ha, by simpa [d, hv, hw] using hc v w hv hw ha⟩
  have hmin (v : Fin n) : 2 ≤ K.degree v := by
    have hd := hG.1.2.1 v
    by_cases hv : v = u
    · subst v
      omega
    have hs : (G.neighborFinset v).erase u ⊆ K.neighborFinset v := by
      intro w hw
      obtain ⟨hwne, hwAdj⟩ := Finset.mem_erase.mp hw
      exact (K.mem_neighborFinset v w).mpr (hconst v hv hwne ((G.mem_neighborFinset v w).mp hwAdj))
    have hh := Finset.card_le_card hs
    rw [K.card_neighborFinset_eq_degree] at hh
    by_cases hm : u ∈ G.neighborFinset v
    · rw [Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree] at hh
      omega
    · rw [Finset.erase_eq_of_notMem hm, G.card_neighborFinset_eq_degree] at hh
      omega
  have hPres (v : Fin n) (hv : v ≠ u) (hvBad : v ∉ bad i) : 3 ≤ K.degree v := by
    have hs : G.neighborFinset v ⊆ K.neighborFinset v := by
      intro w hw
      have ha := (G.mem_neighborFinset v w).mp hw
      apply (K.mem_neighborFinset v w).mpr
      by_cases hwne : w = u
      · subst w
        refine ⟨ha, ?_⟩
        have hci : c v ≠ i := fun hEq =>
          hvBad (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr ha.symm, hEq⟩)
        simpa [d, hv] using hci
      · exact hconst v hv hwne ha
    have hh := Finset.card_le_card hs
    rw [G.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree] at hh
    exact (hG.1.2.1 v).trans hh
  have hDef : degreeDefectCount K ≤ 3 := by
    change (Finset.univ.filter fun v => K.degree v < 3).card ≤ 3
    by_cases huSub : K.degree u < 3
    · have hInc : (Finset.univ.filter fun v => K.degree v < 3) ⊆ insert u (bad i) := by
        intro v hv
        by_contra hh
        have hne : v ≠ u := fun he => hh (Finset.mem_insert.mpr (Or.inl he))
        have hBad : v ∉ bad i := fun hb => hh (Finset.mem_insert.mpr (Or.inr hb))
        exact (not_lt_of_ge (hPres v hne hBad)) (Finset.mem_filter.mp hv).2
      have hCount := Finset.card_le_card hInc
      have hInsert := Finset.card_insert_le u (bad i)
      omega
    · have hInc : (Finset.univ.filter fun v => K.degree v < 3) ⊆ bad i := by
        intro v hv
        have hd := (Finset.mem_filter.mp hv).2
        have hne : v ≠ u := fun e => huSub (e ▸ hd)
        by_contra hb
        exact (not_lt_of_ge (hPres v hne hb)) hd
      have hCount := Finset.card_le_card hInc
      omega
  let X : Finset (Fin n) := Finset.univ.filter fun v => d v = false
  let Y : Finset (Fin n) := Finset.univ.filter fun v => d v = true
  have hBip : K.IsBipartiteWith (X : Set (Fin n)) (Y : Set (Fin n)) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro v hv hw
      simp [X, Y] at hv hw
      simp_all
    · intro a b h
      have hab : d a ≠ d b := h.2
      cases ha : d a <;> cases hb : d b <;> simp_all [X, Y]
  let : Nonempty (Fin n) := ⟨u⟩
  exact no_bipartite_min_degree_two_three_defects hL (by simp) hmin hno hDef hBip

/-- The first bound, retained as a corollary of the sharper one. -/
theorem bipartizing_vertex_degree_ge_six {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ a b, a ≠ u → b ≠ u → G.Adj a b → c a ≠ c b) :
    6 ≤ G.degree u :=
  (by decide : 6 ≤ 8).trans (bipartizing_vertex_degree_ge_eight hG u c hc)

end TruthMines.ErdosGyarfasPowerTwoCycles
