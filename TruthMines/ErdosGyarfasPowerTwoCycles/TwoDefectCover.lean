import TruthMines.ErdosGyarfasPowerTwoCycles.TwoDefectBipartization

/-! Deleting a port before doubling imposes an exact-length obstruction
on a compact two-defect graph. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- Each lifted vertex has the degree of its original vertex. -/
theorem degree_bipartiteDoubleCover_eq {V : Type*} [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (v : V ⊕ V) :
    K.bipartiteDoubleCover.degree v = K.degree (v.elim id id) := by
  classical
  cases v with
  | inl x =>
    rw [← K.bipartiteDoubleCover.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => ?_)
      (fun _ _ _ _ h => Sum.inr_injective h) (fun y hy => ?_)
    · exact (K.bipartiteDoubleCover.mem_neighborFinset (Sum.inl x) _).mpr
        ((K.mem_neighborFinset x y).mp hy)
    · have h := (K.bipartiteDoubleCover.mem_neighborFinset (Sum.inl x) y).mp hy
      cases y with
      | inl y => exact h.elim
      | inr y => exact ⟨y, (K.mem_neighborFinset x y).mpr h, rfl⟩
  | inr x =>
    rw [← K.bipartiteDoubleCover.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun y _ => Sum.inl y) (fun y hy => ?_)
      (fun _ _ _ _ h => Sum.inl_injective h) (fun y hy => ?_)
    · exact (K.bipartiteDoubleCover.mem_neighborFinset (Sum.inr x) _).mpr
        ((K.mem_neighborFinset x y).mp hy)
    · have h := (K.bipartiteDoubleCover.mem_neighborFinset (Sum.inr x) y).mp hy
      cases y with
      | inl y => exact ⟨y, (K.mem_neighborFinset x y).mpr h, rfl⟩
      | inr y => exact h.elim

/-- The bipartite double cover of a subcubic graph doubles its deficit. -/
theorem subcubic_deficit_bipartiteDoubleCover {V : Type*} [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj] :
    subcubicDeficit K.bipartiteDoubleCover = 2 * subcubicDeficit K := by
  rw [subcubicDeficit, Fintype.sum_sum_type, subcubicDeficit, two_mul]
  simp only [degree_bipartiteDoubleCover_eq, Sum.elim_inl, Sum.elim_inr, id_eq]
  rfl

/-- Delete one degree-two vertex in a compact two-defect graph and take its
bipartite double cover. Either that cover has a dyadic cycle, or there is
a smaller two-defect graph on at most two thirds of the original order. -/
theorem two_defect_port_deleted_cover_or_smaller {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V < n) (hLarge : 6 ≤ Fintype.card V)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    (x : V) (hx : K.degree x = 2) :
    HasPowerOfTwoCycle (K.induce ((Finset.univ \ {x} : Finset V) : Set V)).bipartiteDoubleCover ∨
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      3 * Fintype.card W ≤ 2 * Fintype.card V ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let S : Finset V := Finset.univ \ {x}
  let K' := K.induce (S : Set V)
  let H := K'.bipartiteDoubleCover
  by_cases h : HasPowerOfTwoCycle H
  · exact Or.inl h
  right
  have hS : Fintype.card ↥(S : Set V) + 1 = Fintype.card V := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    change (Finset.univ \ {x} : Finset V).card + 1 = Fintype.card V
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
    omega
  have hHS : Fintype.card (↥(S : Set V) ⊕ ↥(S : Set V)) + 2 = 2 * Fintype.card V := by
    rw [Fintype.card_sum]
    omega
  have hSubK' (v : ↥(S : Set V)) : K'.degree v ≤ 3 := by
    have he := degree_induce_complement_add_inside K {x} v
    change K'.degree v + _ = _ at he
    have h := hSub v.1
    omega
  have hSubH (v) : H.degree v ≤ 3 := by
    change K'.bipartiteDoubleCover.degree v ≤ 3
    rw [degree_bipartiteDoubleCover_eq]
    exact hSubK' _
  have hDefK' : subcubicDeficit K' = 3 := by
    have he := deficit_induce_complement_add_removed K hSub {x}
    change subcubicDeficit K' + _ = subcubicDeficit K + ∑ y ∈ ({x} : Finset V), degIn K S y at he
    rw [Finset.sum_singleton, Finset.sum_singleton, hDef, hx] at he
    have hDeg := degIn_complement_add_inside K {x} x
    have hNone : degIn K {x} x = 0 := by simp [degIn]
    rw [hNone, add_zero, hx] at hDeg
    change degIn K S x = 2 at hDeg
    omega
  have hDefH : subcubicDeficit H = 6 := by
    change subcubicDeficit K'.bipartiteDoubleCover = 6
    rw [subcubic_deficit_bipartiteDoubleCover, hDefK']
  have hBi (v w : ↥(S : Set V) ⊕ ↥(S : Set V)) (hvw : H.Adj v w) :
      v.isLeft ≠ w.isLeft := by
    cases v <;> cases w <;> simp_all [H]
  obtain ⟨T, J, iJ, hT, hNoJ, hShape⟩ := vertex_minimum_subcubic_bipartite_deficit_six_reduces
    hG (H := H) (by omega) (by omega) h hSubH (fun v => v.isLeft) hBi (by omega)
  let _ : DecidableRel J.Adj := iJ
  refine ⟨↥T, inferInstance, J, iJ, ?_, hNoJ, hShape⟩
  rw [Fintype.card_coe]
  omega


/-- Adjacent degree-two ports of a compact dyadic-free two-defect graph
can both be removed, preserving the two-defect profile. -/
theorem adjacent_two_defect_ports_reduce {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V < n) (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    {x y : V} (hxy : K.Adj x y) (hx : K.degree x = 2) (hy : K.degree y = 2) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      Fintype.card W + 2 = Fintype.card V ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let D : Finset V := {x, y}
  let S : Finset V := Finset.univ \ D
  let J := K.induce (S : Set V)
  have hD : D.card = 2 := by simp [D, hxy.ne]
  have hLarge := K.degree_lt_card_verts x
  rw [hx] at hLarge
  have hSize : Fintype.card ↥(S : Set V) + 2 = Fintype.card V := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    change (Finset.univ \ D).card + 2 = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hD]
    omega
  let _ : Nonempty ↥(S : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hSubJ (v : ↥(S : Set V)) : J.degree v ≤ 3 := by
    have he := degree_induce_complement_add_inside K D v
    change J.degree v + _ = _ at he
    have hh := hSub v.1
    omega
  have hLeft : degIn K D x = 1 := by
    have he : D.filter (K.Adj x) = {y} := by
      ext z
      by_cases hz : z = x
      · subst z
        simp [D, hxy.ne]
      · by_cases hzy : z = y
        · subst z
          simp [D, hxy]
        · simp [D, hz, hzy]
    rw [degIn, he, Finset.card_singleton]
  have hRight : degIn K D y = 1 := by
    have he : D.filter (K.Adj y) = {x} := by
      ext z
      by_cases hz : z = y
      · subst z
        simp [D, hxy.ne.symm]
      · by_cases hzx : z = x
        · subst z
          simp [D, hxy.symm]
        · simp [D, hz, hzx]
    rw [degIn, he, Finset.card_singleton]
  have hOutX : degIn K S x = 1 := by
    have he := degIn_complement_add_inside K D x
    change degIn K S x + _ = _ at he
    rw [hLeft, hx] at he
    omega
  have hOutY : degIn K S y = 1 := by
    have he := degIn_complement_add_inside K D y
    change degIn K S y + _ = _ at he
    rw [hRight, hy] at he
    omega
  have hJ : subcubicDeficit J = 2 := by
    have he := deficit_induce_complement_add_removed K hSub D
    change subcubicDeficit J + _ = subcubicDeficit K + ∑ v ∈ D, degIn K S v at he
    rw [hDef] at he
    have hmem : x ∉ ({y} : Finset V) := Finset.notMem_singleton.mpr hxy.ne
    dsimp only [D] at he
    rw [Finset.sum_insert hmem, Finset.sum_insert hmem, Finset.sum_singleton,
      Finset.sum_singleton, hOutX, hOutY, hx, hy] at he
    omega
  have hNoJ : ¬ HasPowerOfTwoCycle J := no_powerOfTwoCycle_induce hNo
  exact ⟨↥(S : Set V), inferInstance, J, inferInstance, hSize, hNoJ,
    small_subcubic_deficit_two_is_exact hG (by omega) hNoJ hSubJ hJ.le⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
