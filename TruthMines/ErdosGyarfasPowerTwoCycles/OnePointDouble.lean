import TruthMines.ErdosGyarfasPowerTwoCycles.OneDefectCompletion

/-! Identifying the exceptional vertex in two copies saves one vertex
over bridge completion, without making a cycle that switches copies. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped Sym2

private abbrev WedgeVertex {V : Type*} (x : V) := Option (Bool × {v : V // v ≠ x})

private def wedgeFold {V : Type*} (x : V) : WedgeVertex x → V
  | none => x
  | some z => z.2.1

private def wedgeTag {V : Type*} {x : V} (v : WedgeVertex x) : Option Bool :=
  v.map Prod.fst

private noncomputable def wedgeCopy {V : Type*} (x : V) (i : Bool) : V ↪ WedgeVertex x := by
  classical
  let f (v : V) : WedgeVertex x := if h : v = x then none else some (i, ⟨v, h⟩)
  have hf (v : V) : wedgeFold x (f v) = v := by
    by_cases h : v = x <;> simp [f, wedgeFold, h]
  exact ⟨f, fun {a b} h => (hf a).symm.trans ((congrArg (wedgeFold x) h).trans (hf b))⟩

private lemma wedge_copy_self {V : Type*} (x : V) (i : Bool) :
    wedgeCopy x i x = none := by
  classical
  simp [wedgeCopy]

private lemma wedge_copy_of_ne {V : Type*} (x : V) (i : Bool) {v : V} (h : v ≠ x) :
    wedgeCopy x i v = some (i, ⟨v, h⟩) := by
  classical
  simp [wedgeCopy, h]

private lemma wedgeFold_copy {V : Type*} (x : V) (i : Bool) (v : V) :
    wedgeFold x (wedgeCopy x i v) = v := by
  classical
  by_cases h : v = x
  · subst v
    rw [wedge_copy_self]
    rfl
  · rw [wedge_copy_of_ne x i h]
    rfl

private lemma wedge_tag_copy {V : Type*} (x : V) (i : Bool) (v : V)
    (hv : wedgeCopy x i v ≠ none) : wedgeTag (wedgeCopy x i v) = some i := by
  classical
  by_cases h : v = x
  · subst v
    exact (hv (wedge_copy_self x i)).elim
  · rw [wedge_copy_of_ne x i h]
    rfl

private noncomputable def wedgeGraph {V : Type*} (K : SimpleGraph V) (x : V) :
    SimpleGraph (WedgeVertex x) :=
  (K.map (wedgeCopy x false)) ⊔ (K.map (wedgeCopy x true))

private lemma wedge_adj_cases {V : Type*} {K : SimpleGraph V} {x : V}
    {a b : WedgeVertex x} (h : (wedgeGraph K x).Adj a b) :
    ∃ (i : Bool) (v w : V), K.Adj v w ∧ wedgeCopy x i v = a ∧ wedgeCopy x i w = b := by
  rcases h with h | h
  · rcases (SimpleGraph.map_adj _ _ _ _).mp h with ⟨v, w, hv, ha, hb⟩
    exact ⟨false, v, w, hv, ha, hb⟩
  · rcases (SimpleGraph.map_adj _ _ _ _).mp h with ⟨v, w, hv, ha, hb⟩
    exact ⟨true, v, w, hv, ha, hb⟩

private lemma wedge_adj_of_copy {V : Type*} {K : SimpleGraph V} {x : V} (i : Bool)
    {v w : V} (h : K.Adj v w) : (wedgeGraph K x).Adj (wedgeCopy x i v) (wedgeCopy x i w) := by
  cases i
  · exact Or.inl (SimpleGraph.map_adj_apply.mpr h)
  · exact Or.inr (SimpleGraph.map_adj_apply.mpr h)

private def wedgeProjection {V : Type*} (K : SimpleGraph V) (x : V) :
    wedgeGraph K x →g K :=
  ⟨wedgeFold x, fun h => by
    obtain ⟨i, v, w, hv, rfl, rfl⟩ := wedge_adj_cases h
    simpa only [wedgeFold_copy] using hv⟩

private lemma wedge_tag_walk {V : Type*} {K : SimpleGraph V} {x : V} {a b : WedgeVertex x}
    (p : (wedgeGraph K x).Walk a b) (hN : none ∉ p.support) (z : WedgeVertex x)
    (hz : z ∈ p.support) : wedgeTag a = wedgeTag z := by
  induction p with
  | nil =>
    simp at hz
    subst z
    rfl
  | @cons a b c h p ih =>
    rw [Walk.support_cons, List.mem_cons] at hz hN
    rcases hz with rfl | hz
    · rfl
    · have ha : a ≠ none := fun he => hN (Or.inl he.symm)
      have hp : none ∉ p.support := fun he => hN (Or.inr he)
      have hb : b ≠ none := fun he => hp (he ▸ p.start_mem_support)
      have hTag : wedgeTag a = wedgeTag b := by
        obtain ⟨i, v, w, _, rfl, rfl⟩ := wedge_adj_cases h
        exact (wedge_tag_copy x i v ha).trans (wedge_tag_copy x i w hb).symm
      exact hTag.trans (ih hp hz)

private lemma wedge_same_tag_of_fold_eq {V : Type*} {x : V} {a b : WedgeVertex x}
    (h : wedgeFold x a = wedgeFold x b) (hT : wedgeTag a = wedgeTag b) : a = b := by
  cases a with
  | none => cases b <;> simp [wedgeTag] at hT ⊢
  | some a =>
    cases b with
    | none => simp [wedgeTag] at hT
    | some b =>
      exact congrArg some (Prod.ext (Option.some.inj hT) (Subtype.ext h))

private lemma wedge_no_powerOfTwoCycle {V : Type*} {K : SimpleGraph V} (x : V)
    (hK : ¬ HasPowerOfTwoCycle K) : ¬ HasPowerOfTwoCycle (wedgeGraph K x) := by
  classical
  have hProject (u : WedgeVertex x) (p : (wedgeGraph K x).Walk u u) (k : ℕ)
      (hp : p.IsCycle) (hk : 2 ≤ k) (hl : p.length = 2 ^ k)
      (hTag : ∀ a ∈ p.support.tail, ∀ b ∈ p.support.tail,
        wedgeFold x a = wedgeFold x b → a = b) : False := by
    let f := wedgeProjection K x
    let q := p.map f
    have hq : q.support.tail.Nodup := by
      dsimp only [q]
      rw [Walk.support_map, ← List.map_tail]
      exact List.Nodup.map_on (fun a ha b hb h => hTag a ha b hb h) hp.support_nodup
    exact hK ⟨f u, q, k, isCycle_of_3_le_length_and_tail_nodup q
      (by simpa [q] using hp.three_le_length) hq, hk, by simpa [q] using hl⟩
  rintro ⟨u, p, k, hp, hk, hl⟩
  by_cases hN : none ∈ p.support
  · let q := p.rotate none hN
    have hQ : q.IsCycle := hp.rotate hN
    have hQlen : 3 ≤ q.length := hQ.three_le_length
    have hTnl : ¬ q.tail.Nil := by rw [← Walk.length_eq_zero_iff, Walk.length_tail]; omega
    have hD : q.tail.dropLast.support ++ [none] = q.support.tail :=
      (Walk.support_dropLast_concat hTnl).trans (q.support_tail_of_not_nil hQ.not_nil)
    have hNot : none ∉ q.tail.dropLast.support := by
      have hd := hQ.support_nodup
      rw [← hD, List.nodup_append'] at hd
      exact fun he => (hd.2.2 he (by simp))
    refine hProject none q k hQ hk (by simpa [q] using hl) (fun a ha b hb he => ?_)
    rw [← hD, List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact wedge_same_tag_of_fold_eq he
        ((wedge_tag_walk q.tail.dropLast hNot a ha).symm.trans (wedge_tag_walk q.tail.dropLast hNot b hb))
    · cases a with
      | none => rfl
      | some a => exact (a.2.2 he).elim
    · cases b with
      | none => rfl
      | some b => exact (b.2.2 he.symm).elim
    · rfl
  · refine hProject u p k hp hk hl (fun a ha b hb he => ?_)
    exact wedge_same_tag_of_fold_eq he
      ((wedge_tag_walk p hN a (List.mem_of_mem_tail ha)).symm.trans
        (wedge_tag_walk p hN b (List.mem_of_mem_tail hb)))

private lemma wedge_order {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card (WedgeVertex x) = 2 * Fintype.card V - 1 := by
  classical
  have hOne : Fintype.card {v : V // v = x} = 1 := by
    let e : {v : V // v = x} ≃ PUnit.{1} := {
      toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun v => Subtype.ext v.2.symm
      right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  have hC := Fintype.card_subtype_compl (· = x)
  have hPos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [hOne] at hC
  simp only [WedgeVertex, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, hC]
  omega

private lemma wedge_degree {V : Type*} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    [DecidableRel K.Adj] (x : V) (hx : 2 ≤ K.degree x) (hdeg : ∀ v ≠ x, 3 ≤ K.degree v) :
    (by classical exact ∀ y, 3 ≤ (wedgeGraph K x).degree y) := by
  classical
  let Q := wedgeGraph K x
  have hsub (i : Bool) (v : V) : (K.neighborFinset v).map (wedgeCopy x i) ⊆
      Q.neighborFinset (wedgeCopy x i v) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact (Q.mem_neighborFinset _ _).mpr (wedge_adj_of_copy i ((K.mem_neighborFinset _ _).mp hw))
  intro y
  cases y with
  | some y =>
    have hy : wedgeCopy x y.1 y.2.1 = some y := by
      rcases y with ⟨i, ⟨v, hv⟩⟩
      exact wedge_copy_of_ne x i hv
    have hd := Finset.card_le_card (hsub y.1 y.2.1)
    simp only [Finset.card_map, card_neighborFinset_eq_degree] at hd
    have h' : 3 ≤ Q.degree (some y) := by
      rw [← hy]
      exact (hdeg y.2.1 y.2.2).trans hd
    convert h' using 1
  | none =>
    have hpos : (K.neighborFinset x).Nonempty := by
      rw [← Finset.card_pos, K.card_neighborFinset_eq_degree]
      omega
    obtain ⟨z, hz⟩ := hpos
    have hz' := (K.mem_neighborFinset _ _).mp hz
    let a := wedgeCopy x true z
    let T := (K.neighborFinset x).map (wedgeCopy x false)
    have haN : a ≠ none := by rw [show a = _ from wedge_copy_of_ne x true hz'.ne.symm]; simp
    have ha : a ∉ T := by
      intro h
      obtain ⟨v, _, he⟩ := Finset.mem_map.mp h
      have hv : wedgeCopy x false v ≠ none := fun hf => haN (he ▸ hf)
      have hf := (wedge_tag_copy x false v hv).symm.trans ((congrArg wedgeTag he).trans (wedge_tag_copy x true z haN))
      simp at hf
    have hu (i : Bool) := wedge_copy_self x i
    have he : insert a T ⊆ Q.neighborFinset none := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Q.mem_neighborFinset _ _).mpr (by simpa only [hu] using wedge_adj_of_copy (x := x) true hz')
      · have h := hsub false x hy
        rw [hu false] at h
        exact h
    have hh := Finset.card_le_card he
    rw [Finset.card_insert_of_notMem ha, Q.card_neighborFinset_eq_degree] at hh
    have ht : T.card = K.degree x := by simp [T]
    have h' : 3 ≤ Q.degree none := by omega
    convert h' using 1

private lemma wedge_edges {V : Type*} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    [DecidableRel K.Adj] (x : V) :
    (wedgeGraph K x).edgeSet.ncard = 2 * K.edgeFinset.card := by
  classical
  let L := K.map (wedgeCopy x false)
  let R := K.map (wedgeCopy x true)
  have hD : Disjoint L.edgeFinset R.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e
    refine Sym2.ind (fun a b ha hb => ?_) e
    obtain ⟨l, l', _, hLa, hLb⟩ := (SimpleGraph.map_adj _ _ _ _).mp (L.mem_edgeFinset.mp ha)
    obtain ⟨r, r', _, hRa, hRb⟩ := (SimpleGraph.map_adj _ _ _ _).mp (R.mem_edgeFinset.mp hb)
    have hRoot {a : WedgeVertex x} {l r : V} (hLa : wedgeCopy x false l = a)
        (hRa : wedgeCopy x true r = a) : a = none := by
      by_contra he
      have hF := wedge_tag_copy x false l (fun hf => he (hLa ▸ hf))
      have hT := wedge_tag_copy x true r (fun hf => he (hRa ▸ hf))
      rw [hLa] at hF
      rw [hRa, hF] at hT
      contradiction
    have ha' : L.Adj a b := L.mem_edgeFinset.mp ha
    exact ha'.ne ((hRoot hLa hRa).trans (hRoot hLb hRb).symm)
  have he : (L ⊔ R).edgeFinset.card = 2 * K.edgeFinset.card := by
    rw [edgeFinset_sup, Finset.card_union_of_disjoint hD]
    simp only [L, R, card_edgeFinset_map]
    omega
  change (L ⊔ R).edgeSet.ncard = _
  rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet]
  exact he

/-- One-point rather than bridge doubling saves a vertex and exactly
doubles the number of edges of the one-defect graph. No new simple
cycle can cross between the two copies. -/
theorem vertex_double_repairs_one_defect {V : Type*} [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} [DecidableRel K.Adj] (x : V) (hx : 2 ≤ K.degree x)
    (hdeg : ∀ v ≠ x, 3 ≤ K.degree v) (hK : ¬ HasPowerOfTwoCycle K) :
    ∃ (P : SimpleGraph (Fin (2 * Fintype.card V - 1))) (inst : DecidableRel P.Adj),
      IsErdosGyarfasCounterexample P ∧ (let _ : DecidableRel P.Adj := inst
        P.edgeFinset.card = 2 * K.edgeFinset.card) := by
  classical
  let Q := wedgeGraph K x
  let e := Fintype.equivFinOfCardEq (wedge_order x)
  let P := Q.map e.toEmbedding
  let i := Classical.decRel P.Adj
  let f : Q ≃g P := SimpleGraph.Iso.map e Q
  have hPos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hn : ¬ HasPowerOfTwoCycle P := by
    rintro ⟨a, p, k, hp, hk, hl⟩
    exact wedge_no_powerOfTwoCycle x hK
      ⟨f.symm a, p.map f.symm.toHom, k, hp.map f.symm.injective, hk, by simpa using hl⟩
  have hDeg (v : Fin (2 * Fintype.card V - 1)) :
      3 ≤ P.degree v := by
    have he := wedge_degree x hx hdeg (f.symm v)
    simpa using he
  refine ⟨P, i, ⟨by omega, hDeg, hn⟩, ?_⟩
  have he := wedge_edges (K := K) x
  change P.edgeFinset.card = _
  rw [← f.card_edgeFinset_eq, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  exact he

end TruthMines.ErdosGyarfasPowerTwoCycles
