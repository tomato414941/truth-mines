import TruthMines.ErdosGyarfasPowerTwoCycles.BipartiteShoreTheorem

/-! Exact deficit bookkeeping for removing a small star from a shore. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

private theorem degree_induce_complement_add_inside {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V)
    (x : ↥((Finset.univ \ D : Finset V) : Set V)) :
    (H.induce ((Finset.univ \ D : Finset V) : Set V)).degree x + degIn H D x.1 = H.degree x.1 := by
  classical
  let J := H.induce ((Finset.univ \ D : Finset V) : Set V)
  have hJ : J.degree x = ((H.neighborFinset x.1).filter fun y => y ∉ D).card := by
    rw [← J.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ?_)
    · exact Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr
        ((J.mem_neighborFinset x y).mp hy), (Finset.mem_sdiff.mp y.2).2⟩
    · obtain ⟨hy, hyD⟩ := Finset.mem_filter.mp hy
      let y' : ↥((Finset.univ \ D : Finset V) : Set V) :=
        ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyD⟩⟩
      exact ⟨y', (J.mem_neighborFinset x y').mpr (H.mem_neighborFinset x.1 y |>.mp hy), rfl⟩
  have hD : D.filter (H.Adj x.1) = (H.neighborFinset x.1).filter fun y => y ∈ D := by
    ext y
    simp [H.mem_neighborFinset, and_comm]
  change J.degree x + _ = _
  rw [hJ, degIn, hD, ← H.card_neighborFinset_eq_degree, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun y => y ∈ D)

private theorem degIn_complement_add_inside {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) (v : V) :
    degIn H (Finset.univ \ D) v + degIn H D v = H.degree v := by
  have he₁ : (Finset.univ \ D).filter (H.Adj v) = (H.neighborFinset v).filter (fun x => x ∉ D) := by
    ext x
    simp [H.mem_neighborFinset, and_comm]
  have he₂ : D.filter (H.Adj v) = (H.neighborFinset v).filter (fun x => x ∈ D) := by
    ext x
    simp [H.mem_neighborFinset, and_comm]
  rw [degIn, degIn, he₁, he₂, ← H.card_neighborFinset_eq_degree, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun x => x ∈ D)

/-- The remaining degree deficits equal the remaining original deficits
plus exactly one unit for every incidence across the removed vertex set. -/
theorem deficit_induce_complement_add_removed {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hSub : ∀ v, H.degree v ≤ 3) (D : Finset V) :
    subcubicDeficit (H.induce ((Finset.univ \ D : Finset V) : Set V)) +
      (∑ v ∈ D, (3 - H.degree v)) = subcubicDeficit H +
      ∑ v ∈ D, degIn H (Finset.univ \ D) v := by
  classical
  let S : Finset V := Finset.univ \ D
  let J := H.induce (S : Set V)
  have hCross : (∑ v ∈ S, degIn H D v) = ∑ v ∈ D, degIn H S v := by
    simp only [degIn, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : H.Adj v u
    · simp [h, h.symm]
    · have hn : ¬ H.Adj u v := fun hh => h hh.symm
      simp [h, hn]
  have hPart : S ∪ D = Finset.univ := by ext v; by_cases hv : v ∈ D <;> simp [S, hv]
  have hDis : Disjoint S D := Finset.sdiff_disjoint
  have hJ : subcubicDeficit J = ∑ v ∈ S, ((3 - H.degree v) + degIn H D v) := by
    change (∑ x : ↥(S : Set V), (3 - J.degree x)) = _
    rw [← Finset.sum_attach S (fun v => (3 - H.degree v) + degIn H D v)]
    apply Finset.sum_congr rfl
    intro x _
    have he := degree_induce_complement_add_inside H D x
    have h := hSub x.1
    change J.degree x + _ = _ at he
    omega
  change subcubicDeficit J + _ = _
  rw [hJ, Finset.sum_add_distrib, hCross, add_right_comm, ← Finset.sum_union hDis, hPart]
  rfl

private theorem acyclic_subcubic_deficit_lower {V : Type*} [Fintype V] [Nonempty V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hSub : ∀ v, K.degree v ≤ 3)
    (hF : K.IsAcyclic) : Fintype.card V + 2 ≤ subcubicDeficit K := by
  have hE := acyclic_edges_add_one_le_card K hF
  have hsum : (∑ v, K.degree v) + subcubicDeficit K = 3 * Fintype.card V := by
    rw [subcubicDeficit, ← Finset.sum_add_distrib]
    have hh (v : V) : K.degree v + (3 - K.degree v) = 3 := by have h := hSub v; omega
    simp [hh, Nat.mul_comm]
  rw [K.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- A large six-deficit shore cannot contain a degree-two centre with both
neighbours deficient, or a cubic centre incident with all the deficient
vertices of the opposite part. Removing the star leaves the smaller
admissible five- or one-sided six-deficit profile. -/
theorem vertex_minimum_six_deficit_no_deficient_star {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : 2 * Fintype.card V + 4 < 3 * n) (hLarge : 10 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle H) (hSub : ∀ v, H.degree v ≤ 3)
    (c : V → Bool) (hc : ∀ a b, H.Adj a b → c a ≠ c b)
    (hDef : subcubicDeficit H = 6) (y : V)
    (hcy : H.degree y = 2 ∨ H.degree y = 3)
    (hLeaves : ∀ z, H.Adj y z → H.degree z = 2)
    (hAll : H.degree y = 3 → ∀ z, c z ≠ c y → H.degree z < 3 → H.Adj y z) : False := by
  classical
  let T := H.neighborFinset y
  let D := insert y T
  let S : Finset V := Finset.univ \ D
  let J := H.induce (S : Set V)
  have hyNot : y ∉ T := fun h => (H.ne_of_adj ((H.mem_neighborFinset y y).mp h)) rfl
  have hT : T.card = H.degree y := H.card_neighborFinset_eq_degree y
  have hSize : Fintype.card ↥(S : Set V) + (H.degree y + 1) = Fintype.card V := by
    have hD : D.card = H.degree y + 1 := by rw [Finset.card_insert_of_notMem hyNot, hT]
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    change (Finset.univ \ D).card + _ = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hD]
    have h := Finset.card_le_univ D
    omega
  have hYZero : degIn H S y = 0 := by
    unfold degIn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzS, ha⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_sdiff.mp hzS).2 (Finset.mem_insert_of_mem ((H.mem_neighborFinset y z).mpr ha))
  have hLeafOne (x : V) (hx : x ∈ T) : degIn H S x = 1 := by
    have hyx := (H.mem_neighborFinset y x).mp hx
    have hXD : D.filter (H.Adj x) = {y} := by
      ext z
      simp only [D, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => h.symm ▸ ⟨Or.inl rfl, hyx.symm⟩⟩
      rcases h.1 with hzy | hzT
      · exact hzy
      · have hz := hc y z ((H.mem_neighborFinset y z).mp hzT)
        have hx' := hc y x hyx
        have hb := hc x z h.2
        cases a : c y <;> cases b : c z <;> cases d : c x <;> simp_all
    have h := degIn_complement_add_inside H D x
    change degIn H S x + degIn H D x = _ at h
    rw [show degIn H D x = 1 by rw [degIn, hXD, Finset.card_singleton],
      hLeaves x hyx] at h
    omega
  have hCross : (∑ v ∈ D, degIn H S v) = H.degree y := by
    rw [Finset.sum_insert hyNot, hYZero, zero_add]
    have hh : (∑ v ∈ T, degIn H S v) = ∑ _v ∈ T, (1 : ℕ) :=
      Finset.sum_congr rfl hLeafOne
    rw [hh]
    simp [hT]
  have hRemoved : (∑ v ∈ D, (3 - H.degree v)) = 3 := by
    rw [Finset.sum_insert hyNot]
    have hh : (∑ v ∈ T, (3 - H.degree v)) = ∑ _v ∈ T, (1 : ℕ) :=
      Finset.sum_congr rfl (fun v hv => by rw [hLeaves v ((H.mem_neighborFinset y v).mp hv)])
    rw [hh]
    have h := hSub y
    have he : (∑ _v ∈ T, (1 : ℕ)) = H.degree y := by simp [hT]
    rw [he]
    omega
  have hJDef : subcubicDeficit J = 3 + H.degree y := by
    have h := deficit_induce_complement_add_removed H hSub D
    change subcubicDeficit J + _ = _ at h
    rw [hCross, hRemoved, hDef] at h
    omega
  have hJSub (v : ↥(S : Set V)) : J.degree v ≤ 3 := by
    have h := degree_induce_complement_add_inside H D v
    change J.degree v + _ = _ at h
    have hh := hSub v.1
    omega
  have hDProfile : subcubicDeficit J ≤ 5 ∨
      (subcubicDeficit J ≤ 6 ∧ ∃ i, ∀ v, J.degree v < 3 → c v.1 = i) := by
    rcases hcy with h | h
    · exact Or.inl (by rw [hJDef, h])
    · refine Or.inr ⟨by rw [hJDef, h], c y, fun v hv => ?_⟩
      by_contra hn
      have ho : v.1 ∉ D := (Finset.mem_sdiff.mp v.2).2
      have hFull : H.degree v.1 = 3 := by
        have hp := hSub v.1
        by_contra! hb
        exact ho (Finset.mem_insert_of_mem ((H.mem_neighborFinset y v.1).mpr (hAll h v.1 hn (by omega))))
      have hKeep : ∀ w, H.Adj v.1 w → w ∈ S := by
        intro w hw
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hm
        rcases Finset.mem_insert.mp hm with hwy | hwT
        · exact ho (Finset.mem_insert_of_mem ((H.mem_neighborFinset y v.1).mpr (hwy ▸ hw.symm)))
        · have hwt := hc y w ((H.mem_neighborFinset y w).mp hwT)
          have hne := hc v.1 w hw
          cases a : c y <;> cases b : c v.1 <;> cases e : c w <;> simp_all
      have he : J.degree v = H.degree v.1 := degree_induce_eq_full_neighbors H v hKeep
      omega
  have hF : J.IsAcyclic :=
    vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order hG
      (by rcases hcy with h | h <;> omega : 2 * Fintype.card ↥(S : Set V) + 6 < 3 * n)
      (no_powerOfTwoCycle_induce hNo) hJSub (fun v => c v.1) (fun _ _ h => hc _ _ h) hDProfile
  let : Nonempty ↥(S : Set V) := Fintype.card_pos_iff.mp (by
    have hh := hSub y
    omega : 0 < Fintype.card ↥(S : Set V))
  have hlo := acyclic_subcubic_deficit_lower J hJSub hF
  have hh := hSub y
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
