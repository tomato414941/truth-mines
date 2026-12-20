import TruthMines.ErdosGyarfasPowerTwoCycles.BipartizingDegreeEightProfile
import TruthMines.ErdosGyarfasPowerTwoCycles.LowDegreeBipartizingVertex
import TruthMines.ErdosGyarfasPowerTwoCycles.ThinBipartiteInterface

/-! Keeping three same-coloured contacts rules out the smallest possible
bipartizing apex when all other vertices are cubic. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

/-- A bipartizing vertex in an otherwise cubic unrestricted
vertex-minimum counterexample has degree at least nine. -/
theorem unique_high_bipartizing_vertex_degree_ge_nine {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (hCubic : ∀ v ≠ u, G.degree v = 3) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y) :
    9 ≤ G.degree u := by
  classical
  have hu8 := bipartizing_vertex_degree_ge_eight hG u c hc
  by_contra! hu
  have hd8 : G.degree u = 8 := by omega
  obtain ⟨hPort, _, _⟩ := degree_eight_bipartizing_vertex_profile hG u hd8 c hc
  let R := apexCutDropped G u c true
  obtain ⟨P, hPR, hP⟩ := Finset.exists_subset_card_eq (s := R) (show 3 ≤ R.card by
    change 3 ≤ (apexCutDropped G u c true).card
    rw [hPort]
    decide)
  have hp (x : Fin n) (hx : x ∈ P) : G.Adj u x ∧ c x = true := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (hPR hx)
    exact ⟨(G.mem_neighborFinset u x).mp h1, h2⟩
  have huP : u ∉ P := fun h => (hp u h).1.ne rfl
  let F := G.neighborFinset u \ P
  have hF : F.card = 5 := by
    have hLe : P ⊆ G.neighborFinset u := fun x hx => (G.mem_neighborFinset u x).mpr (hp x hx).1
    rw [Finset.card_sdiff_of_subset hLe, G.card_neighborFinset_eq_degree, hd8, hP]
  have huF : u ∉ F := fun h => (G.mem_neighborFinset u u |>.mp (Finset.mem_sdiff.mp h).1).ne rfl
  let K : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∧ (a = u → b ∈ P) ∧ (b = u → a ∈ P)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel K.Adj := fun a b => inferInstanceAs
    (Decidable (G.Adj a b ∧ (a = u → b ∈ P) ∧ (b = u → a ∈ P)))
  have huDeg : K.degree u = 3 := by
    rw [← K.card_neighborFinset_eq_degree, show K.neighborFinset u = P from ?_, hP]
    ext x
    rw [K.mem_neighborFinset]
    change (G.Adj u x ∧ (u = u → x ∈ P) ∧ (x = u → u ∈ P)) ↔ x ∈ P
    refine ⟨fun h => h.2.1 rfl, fun hx => ⟨(hp x hx).1, fun _ => hx, fun he => ?_⟩⟩
    exact ((hp x hx).1.ne he.symm).elim
  have hOther (x : Fin n) (hx : x ≠ u) :
      K.degree x = if x ∈ F then 2 else 3 := by
    by_cases hh : x ∈ F
    · have hax := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hh).1
      have hn := (Finset.mem_sdiff.mp hh).2
      have he : K.neighborFinset x = (G.neighborFinset x).erase u := by
        ext y
        rw [K.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
        change (G.Adj x y ∧ (x = u → y ∈ P) ∧ (y = u → x ∈ P)) ↔ y ≠ u ∧ G.Adj x y
        by_cases hy : y = u <;> simp [hx, hn, hy]
      rw [ite_eq_left hh, ← K.card_neighborFinset_eq_degree, he,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hax.symm),
        G.card_neighborFinset_eq_degree, hCubic x hx]
    · have he : K.neighborFinset x = G.neighborFinset x := by
        ext y
        rw [K.mem_neighborFinset, G.mem_neighborFinset]
        change (G.Adj x y ∧ (x = u → y ∈ P) ∧ (y = u → x ∈ P)) ↔ G.Adj x y
        exact ⟨And.left, fun h => ⟨h, fun he => (hx he).elim, fun he => by
          subst y
          by_contra hnot
          exact hh (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u x).mpr h.symm, hnot⟩)⟩⟩
      rw [ite_eq_right hh, ← K.card_neighborFinset_eq_degree, he, G.card_neighborFinset_eq_degree,
        hCubic x hx]
  have hSub (x : Fin n) : K.degree x ≤ 3 := by
    by_cases hx : x = u
    · subst x
      simp [huDeg]
    · rw [hOther x hx]
      split <;> decide
  have hDef : subcubicDeficit K = 5 := by
    rw [subcubicDeficit, ← hF, ← Finset.filter_univ_mem F, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : x = u
    · subst x
      simp [huDeg, huF]
    · rw [hOther x hh]
      split <;> decide
  let d := apexCutColour u c false
  have hBi (x y : Fin n) (hxy : K.Adj x y) : d x ≠ d y := by
    change G.Adj x y ∧ (x = u → y ∈ P) ∧ (y = u → x ∈ P) at hxy
    by_cases hx : x = u
    · subst x
      have hy := hxy.1.ne.symm
      have hY := (hp y (hxy.2.1 rfl)).2
      simp [d, apexCutColour, hy, hY]
    · by_cases hy : y = u
      · subst y
        have hX := (hp x (hxy.2.2 rfl)).2
        simp [d, apexCutColour, hx, hX]
      · simpa [d, apexCutColour, hx, hy] using hc x y hx hy hxy.1
  have hNo : ¬ HasPowerOfTwoCycle K := by
    intro ⟨x, p, k, hp, hk, hlen⟩
    have hle : K ≤ G := fun _ _ h => h.1
    exact hG.1.2.2 ⟨x, p.mapLe hle, k, hp.mapLe hle, hk, by simpa using hlen⟩
  have hn : 8 < n := by simpa [hd8] using G.degree_lt_card_verts u
  let _ : Nonempty (Fin n) := ⟨u⟩
  have hA := vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order
    hG (H := K) (by rw [Fintype.card_fin]; omega) hNo hSub d hBi (Or.inl hDef.le)
  have hForest := acyclic_card_add_two_le_total_deficit K hA
  rw [Fintype.card_fin, hDef] at hForest
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
