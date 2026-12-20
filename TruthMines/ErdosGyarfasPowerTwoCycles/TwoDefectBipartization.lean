import TruthMines.ErdosGyarfasPowerTwoCycles.BalancedSixShore
import TruthMines.ErdosGyarfasPowerTwoCycles.CubicBipartization

/-! The six-deficit reduction constrains bipartization of a two-defect graph. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- The degree deficit of a spanning subcubic graph is its gap from
cubic degree total. -/
theorem subcubic_deficit_add_twice_edges {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hSub : ∀ v, H.degree v ≤ 3) :
    2 * H.edgeFinset.card + subcubicDeficit H = 3 * Fintype.card V := by
  rw [← H.sum_degrees_eq_twice_card_edges, subcubicDeficit, ← Finset.sum_add_distrib]
  have h (v : V) : H.degree v + (3 - H.degree v) = 3 := by have hh := hSub v; omega
  simp [h, Nat.mul_comm]

/-- The allowed order range and total deficit at most six give a
two-defect reduction even without knowing the two colour deficits. -/
theorem vertex_minimum_subcubic_bipartite_deficit_six_reduces {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : 2 * Fintype.card V + 6 < 3 * n) (hLarge : 10 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle H) (hSub : ∀ v, H.degree v ≤ 3)
    (c : V → Bool) (hc : ∀ a b, H.Adj a b → c a ≠ c b)
    (hDef : subcubicDeficit H ≤ 6) :
    ∃ (S : Finset V) (J : SimpleGraph ↥S) (_ : DecidableRel J.Adj),
      3 * S.card ≤ Fintype.card V + 2 ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hCycle : ¬ H.IsAcyclic := by
    intro hF
    have hF' := acyclic_edges_add_one_le_card H hF
    have hh := subcubic_deficit_add_twice_edges H hSub
    omega
  let X (i : Bool) := Finset.univ.filter fun x => c x = i
  let d (i : Bool) := ∑ v ∈ X i, (3 - H.degree v)
  have hPart : X false ∪ X true = Finset.univ := by ext v; cases hv : c v <;> simp [X, hv]
  have hDis : Disjoint (X false) (X true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    contradiction
  have hSum : subcubicDeficit H = d false + d true := by
    rw [subcubicDeficit, ← hPart, Finset.sum_union hDis]
  have hB : H.IsBipartiteWith (X false : Set V) (X true : Set V) := by
    refine ⟨Set.disjoint_left.mpr (Finset.disjoint_left.mp hDis), ?_⟩
    intro x y h
    have hn := hc x y h
    cases hx : c x <;> cases hy : c y <;> simp_all [X]
  have hSide (i : Bool) : (∑ x ∈ X i, H.degree x) + d i = 3 * (X i).card := by
    change (∑ x ∈ X i, H.degree x) + (∑ x ∈ X i, (3 - H.degree x)) = _
    rw [← Finset.sum_add_distrib]
    have he (x : V) : H.degree x + (3 - H.degree x) = 3 := by have h := hSub x; omega
    simp [he, Nat.mul_comm]
  have hSX := hSide false
  have hSY := hSide true
  have hBal := H.isBipartiteWith_sum_degrees_eq (s := X false) (t := X true) hB
  have hFull : subcubicDeficit H = 6 := by
    by_contra! h
    exact hCycle (vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order hG hOrder hNo
      hSub c hc (Or.inl (by omega)))
  have hNonzero (i : Bool) : 0 < d i := by
    by_contra! e
    have he : d i = 0 := by omega
    have hh (v : V) (hv : H.degree v < 3) : c v = !i := by
      have hz : c v ≠ i := by
        intro hvC
        have hm : v ∈ X i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩
        have hle := Finset.single_le_sum (f := fun w => 3 - H.degree w)
          (fun _ _ => Nat.zero_le _) hm
        change _ ≤ d i at hle
        omega
      cases hi : i <;> cases hv' : c v <;> simp_all
    exact hCycle (vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order hG hOrder hNo
      hSub c hc (Or.inr ⟨hDef, !i, hh⟩))
  have heB (i : Bool) : d i = 3 := by
    have h₁ := hNonzero false
    have h₂ := hNonzero true
    cases i <;> omega
  have hcEx : ∃ (x : V) (q : H.Walk x x), q.IsCycle := by
    by_contra! h
    exact hCycle (fun x q => h x q)
  obtain ⟨x, q, hq⟩ := hcEx
  exact vertex_minimum_balanced_six_cyclic_shore_to_two_defects hG (by omega) hLarge hNo hSub
    c hc heB q hq

/-- If at most two edges can be deleted from a sufficiently small
two-defect graph to leave a bipartite spanning graph, then it is not a
minimum two-defect example: a new one has at most a third as many
vertices (rounding up). -/
theorem two_defect_bipartite_spanning_to_smaller {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {K H : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel H.Adj]
    (hOrder : 2 * Fintype.card V + 6 < 3 * n) (hLarge : 10 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    (hHK : H ≤ K) (hRemove : K.edgeFinset.card ≤ H.edgeFinset.card + 2)
    (c : V → Bool) (hc : ∀ a b, H.Adj a b → c a ≠ c b) :
    ∃ (S : Finset V) (J : SimpleGraph ↥S) (_ : DecidableRel J.Adj),
      3 * S.card ≤ Fintype.card V + 2 ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  have hSubH (v : V) : H.degree v ≤ 3 := by
    rw [← H.card_neighborFinset_eq_degree]
    have hSubN : H.neighborFinset v ⊆ K.neighborFinset v :=
      fun w hw => (K.mem_neighborFinset v w).mpr (hHK ((H.mem_neighborFinset v w).mp hw))
    have hCount := Finset.card_le_card hSubN
    rw [K.card_neighborFinset_eq_degree] at hCount
    exact hCount.trans (hSub v)
  have hNoH : ¬ HasPowerOfTwoCycle H := by
    rintro ⟨v, p, k, hp, hk, hl⟩
    let f := SimpleGraph.Hom.ofLE hHK
    exact hNo ⟨v, p.map f, k, hp.map (fun _ _ h => h), hk, by simpa using hl⟩
  have hHKd := subcubic_deficit_add_twice_edges K hSub
  have hHDd := subcubic_deficit_add_twice_edges H hSubH
  exact vertex_minimum_subcubic_bipartite_deficit_six_reduces hG hOrder hLarge hNoH hSubH
    c hc (by omega)


/-- Deleting two adjacent vertices to get a bipartite graph from a
two-defect graph of order at least twelve gives a two-defect graph
with at most one third of the original order. -/
theorem two_defect_adjacent_pair_bipartization_to_smaller {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V + 2 < 3 * n) (hLarge : 12 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    {x y : V} (hxy : K.Adj x y)
    (c : ↥((Finset.univ \ {x, y} : Finset V) : Set V) → Bool)
    (hc : ∀ a b, K.Adj a.1 b.1 → c a ≠ c b) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      3 * Fintype.card W ≤ Fintype.card V ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let D : Finset V := {x, y}
  let S : Finset V := Finset.univ \ D
  let H := K.induce (S : Set V)
  have hD : D.card = 2 := by simp [D, hxy.ne]
  have hSize : Fintype.card ↥(S : Set V) + 2 = Fintype.card V := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    change (Finset.univ \ D).card + 2 = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hD]
    omega
  have hSubH (v : ↥(S : Set V)) : H.degree v ≤ 3 := by
    have he := degree_induce_complement_add_inside K D v
    change H.degree v + _ = _ at he
    have hh := hSub v.1
    omega
  have hCross (v : V) (hv : v ∈ D) : degIn K S v ≤ 2 := by
    have he := degIn_complement_add_inside K D v
    change degIn K S v + _ = _ at he
    have hy : 0 < degIn K D v := by
      apply Finset.card_pos.mpr
      rcases Finset.mem_insert.mp hv with hv' | hv'
      · subst v
        exact ⟨y, Finset.mem_filter.mpr ⟨by simp [D], hxy⟩⟩
      · have hv'' : v = y := Finset.mem_singleton.mp hv'
        subst v
        exact ⟨x, Finset.mem_filter.mpr ⟨by simp [D], hxy.symm⟩⟩
    have hh := hSub v
    omega
  have hCount : (∑ v ∈ D, degIn K S v) ≤ 4 := by
    calc
      _ ≤ ∑ _v ∈ D, (2 : ℕ) := Finset.sum_le_sum hCross
      _ = 4 := by simp [hD]
  have hDefH : subcubicDeficit H ≤ 6 := by
    have he := deficit_induce_complement_add_removed K hSub D
    change subcubicDeficit H + _ = subcubicDeficit K + (∑ v ∈ D, degIn K S v) at he
    omega
  obtain ⟨T, J, iJ, hSmall, hNoJ, hExact⟩ := vertex_minimum_subcubic_bipartite_deficit_six_reduces
    hG (H := H) (by omega) (by omega) (no_powerOfTwoCycle_induce hNo) hSubH c hc hDefH
  let _ : DecidableRel J.Adj := iJ
  refine ⟨↥T, inferInstance, J, iJ, ?_, hNoJ, hExact⟩
  rw [Fintype.card_coe]
  omega


/-- Restoring two nonadjacent vertices of a subcubic graph can make at
most one extra edge monochromatic at each restored vertex. -/
theorem nonadjacent_pair_bipartization_has_two_edge_cut {V : Type*} [Fintype V]
    [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hSub : ∀ v, K.degree v ≤ 3) (x y : V) (hxy : x ≠ y) (hNoAdj : ¬ K.Adj x y)
    (c : ↥((Finset.univ \ {x, y} : Finset V) : Set V) → Bool)
    (hc : ∀ a b, K.Adj a.1 b.1 → c a ≠ c b) :
    ∃ d : V → Bool, K.edgeFinset.card ≤ (spanningColourCut K d).edgeFinset.card + 2 := by
  classical
  let S : Finset V := Finset.univ \ {x, y}
  let p (v : V) := if h : v ∈ S then c ⟨v, h⟩ else false
  let Q (v : V) (i : Bool) := (K.neighborFinset v).filter fun w => p w = i
  let m (v : V) := decide ((Q v true).card ≤ (Q v false).card)
  let d (v : V) := if v = x ∨ v = y then m v else p v
  let J := spanningColourCut K d
  let B : SimpleGraph V :=
    { Adj := fun v w => K.Adj v w ∧ d v = d w
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => (K.ne_of_adj h.1) rfl⟩ }
  let _ : DecidableRel B.Adj := fun v w => inferInstanceAs (Decidable (K.Adj v w ∧ d v = d w))
  have hS (v : V) : v ∈ S ↔ v ≠ x ∧ v ≠ y := by simp [S, not_or]
  have hOutside (v : V) (hv : v ∈ S) : d v = p v :=
    ite_eq_right (fun h => h.elim (hS v |>.mp hv).1 (hS v |>.mp hv).2)
  have hInside (v : V) (hv : v = x ∨ v = y) : d v = m v := ite_eq_left hv
  have hNeighbor (v : V) (hv : v = x ∨ v = y) (w : V) (hw : K.Adj v w) : w ∈ S := by
    apply (hS w).mpr
    rcases hv with rfl | rfl
    · exact ⟨hw.ne.symm, fun he => hNoAdj (he ▸ hw)⟩
    · exact ⟨fun he => hNoAdj (he ▸ hw.symm), hw.ne.symm⟩
  have hSum (v : V) : (Q v true).card + (Q v false).card = K.degree v := by
    have he : (K.neighborFinset v).filter (fun w => p w ≠ true) = Q v false := by
      ext w
      cases hw : p w <;> simp [Q, hw]
    rw [← he, ← K.card_neighborFinset_eq_degree]
    exact Finset.card_filter_add_card_filter_not (fun w => p w = true)
  have hMinor (v : V) : (Q v (m v)).card ≤ 1 := by
    have h := hSum v
    have h3 := hSub v
    by_cases he : (Q v true).card ≤ (Q v false).card
    · have he' : m v = true := by simp [m, he]
      rw [he']
      omega
    · have he' : m v = false := by simp [m, he]
      rw [he']
      omega
  have hBdeg (v : V) (hv : v = x ∨ v = y) : B.degree v ≤ 1 := by
    have hEq : B.neighborFinset v = Q v (m v) := by
      ext w
      rw [B.mem_neighborFinset]
      change (K.Adj v w ∧ d v = d w) ↔
        w ∈ (K.neighborFinset v).filter (fun w => p w = m v)
      rw [Finset.mem_filter, K.mem_neighborFinset]
      exact and_congr_right (fun ha => by
        rw [hInside v hv, hOutside w (hNeighbor v hv w ha)]
        exact eq_comm)
    rw [← B.card_neighborFinset_eq_degree, hEq]
    exact hMinor v
  have hBEnds (v w : V) (h : B.Adj v w) : v = x ∨ v = y ∨ w = x ∨ w = y := by
    by_contra! hends
    have hv := (hS v).mpr ⟨hends.1, hends.2.1⟩
    have hw := (hS w).mpr ⟨hends.2.2.1, hends.2.2.2⟩
    have hneq := hc ⟨v, hv⟩ ⟨w, hw⟩ h.1
    have he := h.2
    rw [hOutside v hv, hOutside w hw] at he
    exact hneq (by simpa [p, hv, hw] using he)
  have hBEdges : B.edgeFinset.card ≤ 2 := by
    have hSub' : B.edgeFinset ⊆ B.incidenceFinset x ∪ B.incidenceFinset y := by
      intro a
      induction a using Sym2.ind with
      | h v w =>
        intro ha
        have ha' : B.Adj v w := B.mem_edgeFinset.mp ha
        rw [Finset.mem_union, B.incidenceFinset_eq_filter, B.incidenceFinset_eq_filter]
        rcases hBEnds v w ha' with h | h | h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by simp [h]⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨ha, by simp [h]⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by simp [h]⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨ha, by simp [h]⟩)
    have h₁ := Finset.card_le_card hSub'
    have h₂ := Finset.card_union_le (B.incidenceFinset x) (B.incidenceFinset y)
    rw [B.card_incidenceFinset_eq_degree, B.card_incidenceFinset_eq_degree] at h₂
    have hx := hBdeg x (Or.inl rfl)
    have hy := hBdeg y (Or.inr rfl)
    omega
  have hEQ : K = J ⊔ B := by
    apply SimpleGraph.ext
    funext v w
    apply propext
    change K.Adj v w ↔ (K.Adj v w ∧ d v ≠ d w) ∨ (K.Adj v w ∧ d v = d w)
    exact ⟨fun h => if he : d v = d w then Or.inr ⟨h, he⟩ else Or.inl ⟨h, he⟩,
      fun h => h.elim And.left And.left⟩
  refine ⟨d, ?_⟩
  have hE : K.edgeFinset = J.edgeFinset ∪ B.edgeFinset := by
    ext a
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    rw [← Set.mem_union, ← SimpleGraph.edgeSet_sup, ← hEQ]
  change K.edgeFinset.card ≤ J.edgeFinset.card + 2
  rw [hE]
  have h := Finset.card_union_le J.edgeFinset B.edgeFinset
  omega


/-- A compact two-defect graph of order at least twelve that becomes
bipartite after removing two distinct vertices admits a strictly
smaller two-defect graph, regardless of whether those vertices are
adjacent. -/
theorem two_defect_vertex_pair_bipartization_to_smaller {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V < n) (hLarge : 12 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    {x y : V} (hxy : x ≠ y)
    (c : ↥((Finset.univ \ {x, y} : Finset V) : Set V) → Bool)
    (hc : ∀ a b, K.Adj a.1 b.1 → c a ≠ c b) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      3 * Fintype.card W ≤ Fintype.card V + 2 ∧ Fintype.card W < Fintype.card V ∧
      ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  by_cases ha : K.Adj x y
  · obtain ⟨W, iW, J, iJ, hSize, hJNo, hJExact⟩ :=
      two_defect_adjacent_pair_bipartization_to_smaller hG (by omega) hLarge hNo hSub hDef ha c hc
    let _ : Fintype W := iW
    let _ : DecidableRel J.Adj := iJ
    exact ⟨W, iW, J, iJ, by omega, by omega, hJNo, hJExact⟩
  · obtain ⟨d, hCut⟩ := nonadjacent_pair_bipartization_has_two_edge_cut hSub x y hxy ha c hc
    obtain ⟨S, J, iJ, hSize, hJNo, hJExact⟩ :=
      two_defect_bipartite_spanning_to_smaller hG (H := spanningColourCut K d)
        (by omega) (by omega) hNo hSub hDef (fun _ _ h => h.1) hCut d (fun _ _ h => h.2)
    let _ : DecidableRel J.Adj := iJ
    refine ⟨↥S, inferInstance, J, iJ, ?_, ?_, hJNo, hJExact⟩
    · simpa only [Fintype.card_coe] using hSize
    · rw [Fintype.card_coe]
      omega

end TruthMines.ErdosGyarfasPowerTwoCycles
