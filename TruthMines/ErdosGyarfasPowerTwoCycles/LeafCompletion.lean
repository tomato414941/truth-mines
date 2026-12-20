import TruthMines.ErdosGyarfasPowerTwoCycles.OneDefectCompletion

/-! Deleting a sole leaf before bridge completion. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

/-- Inducing on the complement of a vertex removes at most that one neighbour. -/
theorem degree_induce_erase_one {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (x : V)
    (y : ↥((Finset.univ.erase x : Finset V) : Set V)) :
    (K.induce ((Finset.univ.erase x : Finset V) : Set V)).degree y +
      (if K.Adj y.1 x then 1 else 0) = K.degree y.1 := by
  let S : Finset V := Finset.univ.erase x
  have hm : (K.induce (S : Set V)).degree y = ((K.neighborFinset y.1).erase x).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ => z.1) (fun z hz => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr
        ⟨by simpa [S] using z.2, (K.mem_neighborFinset y.1 z.1).mpr hz⟩
    · obtain ⟨hzx, hzy⟩ := Finset.mem_erase.mp hz
      refine ⟨⟨z, by simp [S, hzx]⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (K.mem_neighborFinset y.1 z).mp hzy
  change (K.induce (S : Set V)).degree y +
    (if K.Adj y.1 x then 1 else 0) = K.degree y.1
  rw [hm]
  by_cases hx : K.Adj y.1 x
  · have hmem := (K.mem_neighborFinset y.1 x).mpr hx
    have hp : 0 < (K.neighborFinset y.1).card := Finset.card_pos.mpr ⟨x, hmem⟩
    simp only [hx, ite_true, Finset.card_erase_of_mem hmem, ← K.card_neighborFinset_eq_degree]
    omega
  · simp [hx]

/-- Induction on a set containing all neighbours preserves a vertex's degree.
The finite enumeration of the induced vertex type can be arbitrary. -/
theorem degree_induce_eq_full_neighbors {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Set V} [Fintype S]
    [DecidableRel (H.induce S).Adj] (v : S) (hs : ∀ w, H.Adj v.1 w → w ∈ S) :
    (H.induce S).degree v = H.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨⟨w, hs w hw⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw

/-- An induced subgraph inherits the absence of dyadic cycles. -/
theorem no_powerOfTwoCycle_induce {V : Type*} {K : SimpleGraph V} {S : Set V}
    (hno : ¬ HasPowerOfTwoCycle K) : ¬ HasPowerOfTwoCycle (K.induce S) := by
  rintro ⟨x, p, k, hp, hk, hlength⟩
  let e := SimpleGraph.Embedding.induce (G := K) S
  exact hno ⟨x.1, p.map e.toHom, k, hp.map e.injective, hk,
    (SimpleGraph.Walk.length_map e.toHom p).trans hlength⟩

/-- A small nonempty dyadic-free graph cannot have only one exceptional
vertex when that vertex has positive degree and all others have degree
at least three. If the exceptional vertex has degree one, prune it first. -/
theorem minimal_counterexample_no_small_one_defect_positive {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalErdosGyarfasCounterexample G)
    {V : Type*} [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hcard : 2 * Fintype.card V < n) (x : V) (hx : 0 < K.degree x)
    (hdeg : ∀ v ≠ x, 3 ≤ K.degree v) (hno : ¬ HasPowerOfTwoCycle K) : False := by
  classical
  by_cases h₂ : 2 ≤ K.degree x
  · exact minimal_counterexample_no_small_one_defect hG hcard x h₂ hdeg hno
  have h₁ : K.degree x = 1 := by omega
  obtain ⟨y, hy⟩ := (K.degree_pos_iff_exists_adj x).mp hx
  let S : Finset V := Finset.univ.erase x
  let y' : ↥(S : Set V) := ⟨y, by simp [S, hy.ne.symm]⟩
  let K' := K.induce (S : Set V)
  have hsize : Fintype.card ↥(S : Set V) ≤ Fintype.card V := Fintype.card_le_of_injective
    Subtype.val Subtype.val_injective
  apply minimal_counterexample_no_small_one_defect hG (K := K') (by omega) y'
  · have h := degree_induce_erase_one K x y'
    change K'.degree y' + _ = K.degree y at h
    have hd := hdeg y hy.ne.symm
    split at h <;> omega
  · intro z hz
    have hnot : ¬ K.Adj z.1 x := by
      intro hzx
      have hy' : y ∈ K.neighborFinset x := (K.mem_neighborFinset x y).mpr hy
      have hzy' : z.1 ∈ K.neighborFinset x := (K.mem_neighborFinset x z.1).mpr hzx.symm
      have hc : (K.neighborFinset x).card = 1 := by simpa using h₁
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
      rw [hw, Finset.mem_singleton] at hy' hzy'
      exact hz (Subtype.ext (hzy'.trans hy'.symm))
    have hzx : z.1 ≠ x := by simpa [S] using z.2
    have hd := hdeg z.1 hzx
    have hh := degree_induce_erase_one K x z
    have heq : K'.degree z = K.degree z.1 := by simpa [K', hnot] using hh
    rw [heq]
    exact hd
  · exact no_powerOfTwoCycle_induce hno

end TruthMines.ErdosGyarfasPowerTwoCycles
