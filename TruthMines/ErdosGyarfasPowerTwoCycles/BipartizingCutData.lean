import TruthMines.ErdosGyarfasPowerTwoCycles.ArbitraryBipartiteShoreInequality

/-! Exact degree changes when a bipartizing vertex is coloured. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

/-- The colour is unchanged away from the distinguished vertex. -/
def apexCutColour {V : Type*} [DecidableEq V] (u : V) (c : V → Bool) (i : Bool)
    (x : V) : Bool := if x = u then i else c x

/-- The spanning cut graph keeps exactly the edges between the two colours. -/
def apexCutGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (u : V) (c : V → Bool) (i : Bool) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ apexCutColour u c i a ≠ apexCutColour u c i b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (c : V → Bool) (i : Bool) : DecidableRel (apexCutGraph G u c i).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ apexCutColour u c i a ≠ apexCutColour u c i b))

/-- Neighbours of the apex lost when the apex is assigned colour i. -/
def apexCutDropped {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (c : V → Bool) (i : Bool) : Finset V := (G.neighborFinset u).filter fun v => c v = i

/-- Every removed edge is incident with the apex; each affected neighbour
loses exactly one edge. -/
theorem apexCutGraph_degree_add_dropped {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (c : V → Bool) (i : Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) (x : V) :
    (apexCutGraph G u c i).degree x +
      (if x = u then (apexCutDropped G u c i).card
        else if x ∈ apexCutDropped G u c i then 1 else 0) = G.degree x := by
  classical
  let K := apexCutGraph G u c i
  let F := apexCutDropped G u c i
  by_cases hx : x = u
  · subst x
    have he : K.neighborFinset u = (G.neighborFinset u).filter fun y => c y ≠ i := by
      ext y
      rw [K.mem_neighborFinset, Finset.mem_filter, G.mem_neighborFinset]
      change (G.Adj u y ∧ apexCutColour u c i u ≠ apexCutColour u c i y) ↔ G.Adj u y ∧ c y ≠ i
      by_cases hy : y = u
      · subst y; simp
      · simp [apexCutColour, hy, ne_comm]
    change K.degree u + (if u = u then F.card else _) = G.degree u
    rw [ite_eq_left rfl, ← K.card_neighborFinset_eq_degree, he, ← G.card_neighborFinset_eq_degree,
      Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := G.neighborFinset u) (p := fun y => c y = i)
  · change K.degree x + (if x = u then F.card else if x ∈ F then 1 else 0) = G.degree x
    rw [ite_eq_right hx]
    by_cases hF : x ∈ F
    · obtain ⟨hux, hci⟩ := Finset.mem_filter.mp hF
      have hxu := ((G.mem_neighborFinset u x).mp hux).symm
      have he : K.neighborFinset x = (G.neighborFinset x).erase u := by
        ext y
        rw [K.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
        change (G.Adj x y ∧ apexCutColour u c i x ≠ apexCutColour u c i y) ↔ y ≠ u ∧ G.Adj x y
        by_cases hy : y = u
        · subst y; simp [apexCutColour, hx, hci]
        · have hd : apexCutColour u c i x = c x := ite_eq_right hx
          have he : apexCutColour u c i y = c y := ite_eq_right hy
          rw [hd, he]
          exact ⟨fun h => ⟨hy, h.1⟩, fun ha => ⟨ha.2, hc x y hx hy ha.2⟩⟩
      rw [ite_eq_left hF, ← K.card_neighborFinset_eq_degree, he,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hxu), ← G.card_neighborFinset_eq_degree]
      have hh := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset x u).mpr hxu⟩
      omega
    · have he : K.neighborFinset x = G.neighborFinset x := by
        ext y
        rw [K.mem_neighborFinset, G.mem_neighborFinset]
        change (G.Adj x y ∧ apexCutColour u c i x ≠ apexCutColour u c i y) ↔ G.Adj x y
        constructor
        · exact And.left
        · intro hxy
          by_cases hy : y = u
          · subst y
            have hi : c x ≠ i := fun h =>
              hF (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u x).mpr hxy.symm, h⟩)
            exact ⟨hxy, by simpa [apexCutColour, hx] using hi⟩
          · exact ⟨hxy, by simpa [apexCutColour, hx, hy] using hc x y hx hy hxy⟩
      rw [ite_eq_right hF, Nat.add_zero, ← K.card_neighborFinset_eq_degree, he,
        G.card_neighborFinset_eq_degree]

/-- The cut graph inherits dyadic-cycle avoidance. -/
theorem apexCutGraph_no_powerOfTwoCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (h : ¬ HasPowerOfTwoCycle G) (u : V) (c : V → Bool) (i : Bool) :
    ¬ HasPowerOfTwoCycle (apexCutGraph G u c i) := by
  have hle : apexCutGraph G u c i ≤ G := fun _ _ h => h.1
  rintro ⟨v, q, k, hq, hk, hl⟩
  exact h ⟨v, q.mapLe hle, k, hq.mapLe hle, hk, by simpa using hl⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
