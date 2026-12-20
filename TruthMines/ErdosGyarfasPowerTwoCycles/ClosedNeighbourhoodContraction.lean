import TruthMines.ErdosGyarfasPowerTwoCycles.SubdivisionReductions

/-! Closed-neighbourhood contraction in a four-cycle-free graph. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- Vertices outside the closed neighbourhood of u. -/
def outsideClosedNeighbourhood {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ \ insert u (G.neighborFinset u)

theorem mem_outsideClosedNeighbourhood {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :
    x ∈ outsideClosedNeighbourhood G u ↔ x ≠ u ∧ ¬ G.Adj u x := by
  simp [outsideClosedNeighbourhood, G.mem_neighborFinset]

/-- The contraction has one new root, and one vertex for each exterior
vertex. Two exterior vertices retain their old adjacency. -/
def closedNeighbourhoodContraction {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    SimpleGraph (Option ↥(outsideClosedNeighbourhood G u)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some z | some z, none => ∃ x, G.Adj u x ∧ G.Adj x z.1
    | some x, some y => G.Adj x.1 y.1
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    intro a h
    cases a
    · exact h
    · exact h.ne rfl⟩

noncomputable instance {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel (closedNeighbourhoodContraction G u).Adj := Classical.decRel _

private theorem neighbours_unique_in_root_of_no_four {V : Type u} {G : SimpleGraph V}
    (hNo : ¬ Has4Cycle G) {u x y z : V} (huz : u ≠ z)
    (hux : G.Adj u x) (huy : G.Adj u y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    x = y := by
  by_contra hxy
  exact hNo ⟨u, x, z, y, huz, hxy, hux, hxz, hyz.symm, huy.symm⟩

private theorem neighbour_has_outside_contact {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hNo : ¬ Has4Cycle G)
    {u x : V} (hux : G.Adj u x) (hdx : 3 ≤ G.degree x) :
    ∃ y ∈ outsideClosedNeighbourhood G u, G.Adj x y := by
  let A := (G.neighborFinset x).erase u
  have haCard : 2 ≤ A.card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm),
      G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨hau, hax⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbu, hbx⟩ := Finset.mem_erase.mp hb
  have hxa := (G.mem_neighborFinset x a).mp hax
  have hxb := (G.mem_neighborFinset x b).mp hbx
  by_cases hua : G.Adj u a
  · have hub : ¬ G.Adj u b := by
      intro hh
      exact hab (neighbours_unique_in_root_of_no_four hNo hux.ne hua hh hxa.symm hxb.symm)
    exact ⟨b, (mem_outsideClosedNeighbourhood G u b).mpr ⟨hbu, hub⟩, hxb⟩
  · exact ⟨a, (mem_outsideClosedNeighbourhood G u a).mpr ⟨hau, hua⟩, hxa⟩

/-- No exterior degree drops and the new root has degree at least the
original distinguished vertex's degree. -/
theorem closedNeighbourhoodContraction_min_degree {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hNo : ¬ Has4Cycle G)
    (hMin : ∀ x, 3 ≤ G.degree x) (u : V) :
    ∀ z, 3 ≤ (closedNeighbourhoodContraction G u).degree z := by
  classical
  let S := outsideClosedNeighbourhood G u
  let J := closedNeighbourhoodContraction G u
  intro z
  cases z with
  | none =>
    have hExists (x : ↥(G.neighborFinset u)) :
        ∃ y : ↥S, G.Adj x.1 y.1 := by
      obtain ⟨y, hy, hxy⟩ := neighbour_has_outside_contact hNo
        ((G.mem_neighborFinset u x.1).mp x.2) (hMin x.1)
      exact ⟨⟨y, hy⟩, hxy⟩
    choose f hf using hExists
    let g (x : ↥(G.neighborFinset u)) : Option ↥S := some (f x)
    have hg (x : ↥(G.neighborFinset u)) : J.Adj none (g x) :=
      ⟨x.1, (G.mem_neighborFinset u x.1).mp x.2, hf x⟩
    have hInj : Function.Injective g := by
      intro x y he
      have he' : f x = f y := Option.some.inj he
      apply Subtype.ext
      exact neighbours_unique_in_root_of_no_four hNo
        ((mem_outsideClosedNeighbourhood G u (f x).1).mp (f x).2).1.symm
        ((G.mem_neighborFinset u x.1).mp x.2) ((G.mem_neighborFinset u y.1).mp y.2)
        (hf x) (he'.symm ▸ hf y)
    let f' (x : ↥(G.neighborFinset u)) : ↥(J.neighborFinset none) :=
      ⟨g x, (J.mem_neighborFinset none _).mpr (hg x)⟩
    have hCard := Fintype.card_le_of_injective f' (fun _ _ he => hInj (congrArg Subtype.val he))
    rw [Fintype.card_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree,
      J.card_neighborFinset_eq_degree] at hCard
    exact (hMin u).trans hCard
  | some z =>
    have hz := (mem_outsideClosedNeighbourhood G u z.1).mp z.2
    let g (x : ↥(G.neighborFinset z.1)) : Option ↥S :=
      if hx : x.1 ∈ S then some ⟨x.1, hx⟩ else none
    have hContact (x : ↥(G.neighborFinset z.1)) (hx : x.1 ∉ S) : G.Adj u x.1 := by
      have hxu : x.1 ≠ u := by
        intro he
        have hadj := ((G.mem_neighborFinset z.1 x.1).mp x.2).symm
        rw [he] at hadj
        exact hz.2 hadj
      by_contra hax
      exact hx ((mem_outsideClosedNeighbourhood G u x.1).mpr ⟨hxu, hax⟩)
    have hg (x : ↥(G.neighborFinset z.1)) : J.Adj (some z) (g x) := by
      change J.Adj (some z) (if hx : x.1 ∈ S then some ⟨x.1, hx⟩ else none)
      by_cases hx : x.1 ∈ S
      · rw [dite_eq_left hx]
        exact (G.mem_neighborFinset z.1 x.1).mp x.2
      · rw [dite_eq_right hx]
        exact ⟨x.1, hContact x hx, ((G.mem_neighborFinset z.1 x.1).mp x.2).symm⟩
    have hInj : Function.Injective g := by
      intro x y he
      apply Subtype.ext
      by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S
      · have he' : (⟨x.1, hx⟩ : ↥S) = ⟨y.1, hy⟩ := by simpa only [g, dite_eq_left hx, dite_eq_left hy, Option.some.injEq] using he
        exact congrArg (fun w : ↥S => w.1) he'
      · simp [g, hx, hy] at he
      · simp [g, hx, hy] at he
      · exact neighbours_unique_in_root_of_no_four hNo hz.1.symm (hContact x hx)
          (hContact y hy) ((G.mem_neighborFinset z.1 x.1).mp x.2).symm
          ((G.mem_neighborFinset z.1 y.1).mp y.2).symm
    let f' (x : ↥(G.neighborFinset z.1)) : ↥(J.neighborFinset (some z)) :=
      ⟨g x, (J.mem_neighborFinset (some z) _).mpr (hg x)⟩
    have hCard := Fintype.card_le_of_injective f' (fun _ _ he => hInj (congrArg Subtype.val he))
    rw [Fintype.card_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree,
      J.card_neighborFinset_eq_degree] at hCard
    exact (hMin z.1).trans hCard

/-- A minimum counterexample's closed-neighbourhood contraction is strictly
smaller and has a dyadic cycle. The next step is to open such a cycle at the
contracted vertex and record the two different attachment vertices. -/
theorem vertex_minimum_contracted_neighbourhood_has_dyadic {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G) (u : Fin n) :
    HasPowerOfTwoCycle (closedNeighbourhoodContraction G u) := by
  classical
  let S := outsideClosedNeighbourhood G u
  let J := closedNeighbourhoodContraction G u
  have hNo : ¬ Has4Cycle G := fun h => hG.1.2.2 (has4Cycle_imp_hasPowerOfTwoCycle h)
  have hd := closedNeighbourhoodContraction_min_degree hNo hG.1.2.1 u
  have hCard : Fintype.card (Option ↥S) < n := by
    rw [Fintype.card_option, Fintype.card_coe]
    have hNe : u ∉ G.neighborFinset u := fun h => ((G.mem_neighborFinset u u).mp h).ne rfl
    have hA : (insert u (G.neighborFinset u)).card = G.degree u + 1 := by
      rw [Finset.card_insert_of_notMem hNe, G.card_neighborFinset_eq_degree]
    have hLe : (insert u (G.neighborFinset u)).card ≤ n := by simpa using Finset.card_le_univ (insert u (G.neighborFinset u))
    change ((Finset.univ : Finset (Fin n)) \ insert u (G.neighborFinset u)).card + 1 < n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
    have hU := hG.1.2.1 u
    omega
  obtain ⟨G', iG', hLex⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  by_contra hJ
  have he : ¬ HasPowerOfTwoCycle J := hJ
  obtain ⟨z, _, hdeg⟩ := degeneracy2_of_no_powerOfTwoCycle_lt hLex hCard J he
    Finset.univ ⟨none, Finset.mem_univ _⟩
  have hDegree : J.degree z ≤ 2 := by
    rw [← J.card_neighborFinset_eq_degree, J.neighborFinset_eq_filter]
    exact hdeg
  exact (Nat.not_le.mpr (by omega : J.degree z < 3)) (hd z)

private def contractionOutsideSet {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Set (Option ↥(outsideClosedNeighbourhood G u)) := {z | z ≠ none}

private def contractionOutsideLift {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (closedNeighbourhoodContraction G u).induce (contractionOutsideSet G u) →g G where
  toFun x := match x with
    | ⟨some z, _⟩ => z.1
    | ⟨none, h⟩ => (h rfl).elim
  map_rel' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a with
    | none => exact (ha rfl).elim
    | some x =>
      cases b with
      | none => exact (hb rfl).elim
      | some y => exact h

private theorem contractionOutsideLift_injective {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Function.Injective (contractionOutsideLift G u) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases a with
  | none => exact (ha rfl).elim
  | some x =>
    cases b with
    | none => exact (hb rfl).elim
    | some y =>
      change x.1 = y.1 at h
      exact Subtype.ext (congrArg Option.some (Subtype.ext h))

private theorem contractionOutsideLift_mem {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (x : contractionOutsideSet G u) :
    contractionOutsideLift G u x ∈ outsideClosedNeighbourhood G u := by
  rcases x with ⟨a, ha⟩
  cases a with
  | none => exact (ha rfl).elim
  | some z => exact z.2

/-- Every vertex of an unrestricted order-minimum counterexample has two
distinct neighbours joined by a dyadic-length simple path whose entire
interior lies outside its closed neighbourhood. -/
theorem vertex_minimum_has_clean_dyadic_neighbour_path {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G) (u : Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b) (k : ℕ),
      a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ p.IsPath ∧ 2 ≤ k ∧ p.length = 2 ^ k ∧
        ∀ z ∈ p.support.tail.dropLast, z ∈ outsideClosedNeighbourhood G u := by
  classical
  let S := outsideClosedNeighbourhood G u
  let J := closedNeighbourhoodContraction G u
  let U := contractionOutsideSet G u
  let f := contractionOutsideLift G u
  obtain ⟨x, w, k, hw, hk, hl⟩ := vertex_minimum_contracted_neighbourhood_has_dyadic hG u
  have hp4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hRoot : none ∈ w.support := by
    by_contra h
    have hAway (z) (hz : z ∈ w.support) : z ∈ U := fun he => h (he ▸ hz)
    let t := w.induce U hAway
    have hmap : t.map (SimpleGraph.Embedding.induce (G := J) U).toHom = w :=
      w.map_induce hAway
    have ht : t.IsCycle := SimpleGraph.Walk.IsCycle.of_map (hmap.symm ▸ hw)
    have htLen : t.length = w.length := by
      calc
        t.length = (t.map (SimpleGraph.Embedding.induce (G := J) U).toHom).length :=
          (SimpleGraph.Walk.length_map _ t).symm
        _ = w.length := congrArg (fun p : J.Walk x x => p.length) hmap
    have hLen : (t.map f).length = 2 ^ k := by
      rw [SimpleGraph.Walk.length_map, htLen, hl]
    exact hG.1.2.2 ⟨_, t.map f, k, ht.map (contractionOutsideLift_injective G u), hk, hLen⟩
  let q := w.rotate none hRoot
  have hq : q.IsCycle := hw.rotate hRoot
  have hqLen : q.length = 2 ^ k := by rw [SimpleGraph.Walk.length_rotate, hl]
  have hTailNN : ¬ q.tail.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail, hqLen]
    omega
  let r := q.tail.dropLast
  have hrPath : r.IsPath := hq.isPath_tail.dropLast
  have hrLen : r.length + 2 = 2 ^ k := by
    change q.tail.dropLast.length + 2 = _
    rw [SimpleGraph.Walk.length_dropLast, SimpleGraph.Walk.length_tail, hqLen]
    omega
  have hAvoid : none ∉ r.support := by
    intro h
    have he : r.support ++ [none] = q.tail.support :=
      SimpleGraph.Walk.support_dropLast_concat hTailNN
    have hn : (r.support ++ [none]).Nodup := he ▸ hq.isPath_tail.support_nodup
    exact (List.nodup_append'.mp hn).2.2 h (by simp)
  have hrAway (z) (hz : z ∈ r.support) : z ∈ U := fun he => hAvoid (he ▸ hz)
  have hFirst : J.Adj none q.snd := q.adj_snd hq.not_nil
  have hLast : J.Adj q.tail.penultimate none := q.tail.adj_penultimate hTailNN
  have hStart : ∃ z : ↥S, q.snd = some z := by
    cases he : q.snd with
    | none => exact (J.ne_of_adj hFirst he.symm).elim
    | some z => exact ⟨z, rfl⟩
  have hEnd : ∃ z : ↥S, q.tail.penultimate = some z := by
    cases he : q.tail.penultimate with
    | none => exact (J.ne_of_adj hLast he).elim
    | some z => exact ⟨z, rfl⟩
  obtain ⟨s, hs⟩ := hStart
  obtain ⟨t, ht⟩ := hEnd
  have haEx : J.Adj none (some s) := hs ▸ hFirst
  have hbEx : J.Adj (some t) none := ht ▸ hLast
  obtain ⟨a, hua, has⟩ := haEx
  obtain ⟨b, hub, hbt⟩ := hbEx
  let ri := r.induce U hrAway
  have hrmap : ri.map (SimpleGraph.Embedding.induce (G := J) U).toHom = r :=
    r.map_induce hrAway
  have hriPath : ri.IsPath := SimpleGraph.Walk.IsPath.of_map (hrmap.symm ▸ hrPath)
  have hriLen : ri.length = r.length := by
    calc
      ri.length = (ri.map (SimpleGraph.Embedding.induce (G := J) U).toHom).length :=
        (SimpleGraph.Walk.length_map _ ri).symm
      _ = r.length := congrArg (fun p : J.Walk q.snd q.tail.penultimate => p.length) hrmap
  have he1 : f ⟨q.snd, hrAway _ r.start_mem_support⟩ = s.1 := by
    rw [show (⟨q.snd, hrAway _ r.start_mem_support⟩ : U) =
      ⟨some s, by change some s ≠ none; simp⟩ from Subtype.ext hs]
    rfl
  have he2 : f ⟨q.tail.penultimate, hrAway _ r.end_mem_support⟩ = t.1 := by
    rw [show (⟨q.tail.penultimate, hrAway _ r.end_mem_support⟩ : U) =
      ⟨some t, by change some t ≠ none; simp⟩ from Subtype.ext ht]
    rfl
  let p := (ri.map f).copy he1 he2
  have hpPath : p.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simpa only [p, SimpleGraph.Walk.support_copy] using
      (hriPath.map (contractionOutsideLift_injective G u)).support_nodup
  have hpLen : p.length + 2 = 2 ^ k := by
    simp only [p, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hriLen, hrLen]
  have hpOut (z : Fin n) (hz : z ∈ p.support) : z ∈ S := by
    rw [show p.support = (ri.map f).support from SimpleGraph.Walk.support_copy ..,
      SimpleGraph.Walk.support_map] at hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    exact contractionOutsideLift_mem G u v
  have haNot : a ∉ p.support := fun ha =>
    ((mem_outsideClosedNeighbourhood G u a).mp (hpOut a ha)).2 hua
  have hbNot : b ∉ p.support := fun hb =>
    ((mem_outsideClosedNeighbourhood G u b).mp (hpOut b hb)).2 hub
  have hab : a ≠ b := by
    intro he
    subst b
    let p' := SimpleGraph.Walk.cons has (p.concat hbt.symm)
    have hp'Len : p'.length = 2 ^ k := by
      change (p.concat hbt.symm).length + 1 = _
      rw [SimpleGraph.Walk.length_concat]
      omega
    have hLen3 : 3 ≤ p'.length := by omega
    have hCycle : p'.IsCycle := isCycle_of_3_le_length_and_tail_nodup p' hLen3
      (by change (p.concat hbt.symm).support.Nodup; exact (hpPath.concat haNot hbt.symm).support_nodup)
    exact hG.1.2.2 ⟨a, p', k, hCycle, hk, hp'Len⟩
  let p' := SimpleGraph.Walk.cons has (p.concat hbt.symm)
  refine ⟨a, b, p', k, hab, hua, hub, ?_, hk, ?_, ?_⟩
  · apply (hpPath.concat hbNot hbt.symm).cons
    simpa [SimpleGraph.Walk.support_concat, hab] using haNot
  · change (p.concat hbt.symm).length + 1 = _
    rw [SimpleGraph.Walk.length_concat]
    omega
  · intro z hz
    change z ∈ (p.concat hbt.symm).support.dropLast at hz
    rw [SimpleGraph.Walk.support_concat, List.dropLast_concat] at hz
    exact hpOut z hz

private theorem clean_neighbour_path_support_avoids_centre {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V}
    {p : G.Walk a b} (ha : G.Adj u a) (hb : G.Adj u b) (hp : 2 ≤ p.length)
    (hClean : ∀ z ∈ p.support.tail.dropLast, z ∈ outsideClosedNeighbourhood G u) :
    u ∉ p.support := by
  intro hm
  have hP : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hT : ¬ p.tail.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail]
    omega
  have hm' : u ∈ p.support.tail := by
    rw [← p.cons_support_tail hP, List.mem_cons] at hm
    simpa only [p.support_tail_of_not_nil hP] using hm.resolve_left ha.ne
  have he := SimpleGraph.Walk.support_dropLast_concat hT
  rw [SimpleGraph.Walk.support_dropLast hT, p.support_tail_of_not_nil hP] at he
  rw [← he, List.mem_append] at hm'
  rcases hm' with h | h
  · exact ((mem_outsideClosedNeighbourhood G u u).mp (hClean u h)).1 rfl
  · exact hb.ne (by simpa using h)

/-- Each vertex lies on a simple cycle of length two more than a dyadic
length, with the centre absent from the interior of the witness path. -/
theorem vertex_minimum_cycle_dyadic_add_two_through {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G) (u : Fin n) :
    ∃ (c : G.Walk u u) (k : ℕ), c.IsCycle ∧ 2 ≤ k ∧ c.length = 2 ^ k + 2 := by
  obtain ⟨a, b, p, k, _, ha, hb, hp, hk, hl, hClean⟩ :=
    vertex_minimum_has_clean_dyadic_neighbour_path hG u
  have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hN := clean_neighbour_path_support_avoids_centre ha hb (by omega : 2 ≤ p.length) hClean
  let c := SimpleGraph.Walk.cons ha (p.concat hb.symm)
  have hcLen : c.length = 2 ^ k + 2 := by
    change (p.concat hb.symm).length + 1 = _
    rw [SimpleGraph.Walk.length_concat, hl]
  exact ⟨c, k, isCycle_of_3_le_length_and_tail_nodup c (by omega)
    (by change (p.concat hb.symm).support.Nodup; exact (hp.concat hN hb.symm).support_nodup),
    hk, hcLen⟩

private theorem walk_off_vertex_even_iff_colour {V : Type u} {G : SimpleGraph V} {u : V}
    (d : V → Bool) (hd : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → d x ≠ d y)
    {a b : V} (p : G.Walk a b) (hAway : u ∉ p.support) :
    d a = d b ↔ Even p.length := by
  induction p with
  | @nil a => simp
  | @cons a x b h p ih =>
    have ha : a ≠ u := fun he => hAway (by simp [he])
    have hTail : u ∉ p.support := fun h' => hAway (by simp [h'])
    have hx : x ≠ u := fun he => hTail (he ▸ p.start_mem_support)
    have hax := hd a x ha hx h
    have he : (d a = d b) ↔ ¬ (d x = d b) := by
      cases e₁ : d a <;> cases e₂ : d x <;> cases e₃ : d b <;> simp_all
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, he, ih hTail]

/-- At a bipartizing apex, the clean dyadic path provided by the contraction
joins two contacts in the same colour. -/
theorem vertex_minimum_bipartizing_apex_same_colour_dyadic_path {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (d : Fin n → Bool)
    (hd : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → d x ≠ d y) :
    ∃ (a b : Fin n) (p : G.Walk a b) (k : ℕ),
      a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ d a = d b ∧ p.IsPath ∧ 2 ≤ k ∧ p.length = 2 ^ k ∧
        ∀ z ∈ p.support.tail.dropLast, z ∈ outsideClosedNeighbourhood G u := by
  obtain ⟨a, b, p, k, hab, ha, hb, hp, hk, hl, hClean⟩ :=
    vertex_minimum_has_clean_dyadic_neighbour_path hG u
  have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hN := clean_neighbour_path_support_avoids_centre ha hb (by omega : 2 ≤ p.length) hClean
  refine ⟨a, b, p, k, hab, ha, hb, (walk_off_vertex_even_iff_colour d hd p hN).mpr ?_,
    hp, hk, hl, hClean⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨2 ^ j, ?_⟩
  rw [hl, pow_succ, Nat.mul_two]

end TruthMines.ErdosGyarfasPowerTwoCycles
