module

public import TruthMines.EDSUnitRigidity.Colouring

/-! Rigidity for classical synchronizing permutation groups contained in EDS. -/

@[expose] public section

namespace TruthMines.EDSUnitRigidity

open TruthMines.Core.Automata
open TruthMines.EDSFixedAlphabet

universe u v

theorem primitive_of_synchronizing_group {Q : Type u}
    {G : Subgroup (Equiv.Perm Q)} (hG : SynchronizingGroup G) : Primitive G := by
  classical
  refine ⟨hG.1,fun E hE => ?_⟩
  by_cases h0 : ∀ x y, E.r x y → x = y
  · exact Or.inl h0
  · push Not at h0
    obtain ⟨x,y,hxy,hne⟩ := h0
    let f : Function.End Q := fun x => (Quotient.mk E x).out
    have out_rel (a : Q) : E.r (f a) a := Quotient.exact (Quotient.out_eq (Quotient.mk E a))
    have hnon : ¬ Function.Bijective f := by
      intro hf
      exact hne (hf.1 (congrArg Quotient.out (Quotient.sound hxy)))
    let N : Submonoid (Function.End Q) := {
      carrier := {s | ∀ a b, E.r (s a) (s b) → E.r a b}
      one_mem' := fun _ _ h => h
      mul_mem' := fun ha hb a b h => hb a b (ha _ _ h) }
    have hN : Submonoid.closure (groupMaps G ∪ {f}) ≤ N := by
      apply Submonoid.closure_le.mpr
      rintro s (hUnit | hSingle)
      · obtain ⟨g,rfl⟩ := hUnit
        intro a b h
        have h' := hE g⁻¹ _ _ h
        simpa using h'
      · obtain rfl := Set.mem_singleton_iff.mp hSingle
        intro a b h
        exact E.trans (E.symm (out_rel a)) (E.trans h (out_rel b))
    obtain ⟨c,hc⟩ := hG.2 f hnon
    exact Or.inr (fun a b => (hN hc) a b (E.refl c))

section Graph

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem impossible_graph {G : Subgroup (Equiv.Perm Q)}
    (hG : SynchronizingGroup G) {r : ℕ} (hcard : r < Fintype.card Q)
    (Γ : SimpleGraph Q)
    (hInv : ∀ (g : G) (x y : Q), Γ.Adj x y → Γ.Adj (g.val x) (g.val y))
    (C : Finset Q) (hC : C.card = r) (hClique : (C : Set Q).Pairwise Γ.Adj)
    (colour : Q → Fin r) (hProper : ∀ x y, Γ.Adj x y → colour x ≠ colour y)
    (hEdge : ∃ x y, Γ.Adj x y) : False := by
  classical
  let K : Fin r ≃ ↥C := (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hC)).symm
  let f : Function.End Q := fun x => (K (colour x)).val
  have hnon : ¬ Function.Bijective f := by
    intro hf
    have hc : C = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      obtain ⟨y,rfl⟩ := hf.2 x
      exact (K (colour y)).property
    exact (Nat.ne_of_lt hcard) (by rw [← hC,hc,Finset.card_univ])
  let N : Submonoid (Function.End Q) := {
    carrier := {s | ∀ x y, Γ.Adj x y → Γ.Adj (s x) (s y)}
    one_mem' := fun _ _ h => h
    mul_mem' := fun ha hb x y h => ha _ _ (hb x y h) }
  have hN : Submonoid.closure (groupMaps G ∪ {f}) ≤ N := by
    apply Submonoid.closure_le.mpr
    rintro s (hUnit | hSingle)
    · obtain ⟨g,rfl⟩ := hUnit
      exact hInv g
    · obtain rfl := Set.mem_singleton_iff.mp hSingle
      intro x y ha
      refine hClique (K (colour x)).property (K (colour y)).property ?_
      intro he
      exact hProper x y ha (K.injective (Subtype.ext he))
  obtain ⟨c,hc⟩ := hG.2 f hnon
  obtain ⟨x,y,hxy⟩ := hEdge
  exact Γ.loopless.irrefl c ((hN hc) x y hxy)

private theorem rank_lt_card_of_singular {f : Function.End Q}
    (h : ¬ Function.Bijective f) : mapRank f < Fintype.card Q := by
  by_contra! hbad
  have hc : (im f).card = Fintype.card Q := le_antisymm (Finset.card_le_univ _) hbad
  have hall : im f = Finset.univ := Finset.eq_univ_of_card _ hc
  have hs : Function.Surjective f := by
    intro x
    have hmem : x ∈ im f := hall.symm ▸ Finset.mem_univ _
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hmem
    exact ⟨y,hy⟩
  exact h ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

end Graph

theorem synchronizing_group_rigidity : SynchronizingGroupRigidity.{u} := by
  classical
  intro Q _ _ M G hEDS hM hG f
  by_cases hb : Function.Bijective f.val
  · exact Or.inl hb
  · right
    by_contra hnc
    have hni : ¬ Function.Injective f.val := fun h => hb
      ⟨h,Finite.injective_iff_surjective.mp h⟩
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨x,y,_,_⟩ := hni
    have hdiff : ∃ x y, f.val x ≠ f.val y := by
      by_contra! h
      exact hnc ⟨f.val x,fun y => h y x⟩
    have hfr := (rank_ge_two_iff f.val).mpr hdiff
    have ex : ∃ k, 2 ≤ k ∧ ∃ t : M, mapRank t.val = k :=
      ⟨mapRank f.val,hfr,f,rfl⟩
    let r := Nat.find ex
    obtain ⟨h₂,t,ht⟩ := Nat.find_spec ex
    have hr : MinNonconstantRank M r := ⟨h₂,⟨t,ht⟩,
      fun s hs => Nat.find_min' ex ⟨hs,s,rfl⟩⟩
    have hlt := (hr.2.2 f hfr).trans_lt (rank_lt_card_of_singular hb)
    obtain ⟨hInv,⟨C,hC,hClique⟩,⟨colour,hProper⟩⟩ :=
      primitive_eds_minimum_rank_graph Q M G r hEDS hM (free_from_primitive_units hM (primitive_of_synchronizing_group hG)) hr
    let Γ := minImageGraph M r
    have hEdge : ∃ x y, Γ.Adj x y := by
      have hbig : 1 < C.card := by rw [hC]; exact hr.1
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hbig
      exact ⟨a,b,hClique ha hb hab⟩
    exact impossible_graph hG hlt Γ hInv C hC hClique colour hProper hEdge

theorem synchronizing_unit_reset_bound : SynchronizingUnitResetBound.{u,v} := by
  classical
  intro Q α _ _ _ A G hEDS hM hG hSync
  by_cases hconstant : ∃ a : α, ∃ c : Q, ∀ q, A.step q a = c
  · obtain ⟨a,c,hc⟩ := hconstant
    have hword : A.IsResetWord [a] := ⟨c,fun x => hc x⟩
    exact A.resetThreshold_le_of_card_image_le_one
      ((A.isResetWord_iff_card_image_univ_le_one [a]).mp hword)
  · cases subsingleton_or_nontrivial Q with
    | inl hs =>
      let : Subsingleton Q := hs
      have hword : A.IsResetWord [] := ⟨Classical.choice ‹Nonempty Q›,fun _ => Subsingleton.elim _ _⟩
      apply (A.resetThreshold_le_of_card_image_le_one
        ((A.isResetWord_iff_card_image_univ_le_one []).mp hword)).trans
      simp
    | inr hn =>
      let : Nontrivial Q := hn
      have letters (a : α) : Function.Injective (fun q => A.step q a) := by
        let f : transitionMonoid A := ⟨(fun q => A.step q a),Submonoid.subset_closure ⟨a,rfl⟩⟩
        rcases synchronizing_group_rigidity Q (transitionMonoid A) G hEDS hM hG f with h | h
        · exact h.1
        · exact (hconstant ⟨a,h⟩).elim
      have eval_inj (w : List α) : Function.Injective (fun q => A.eval q w) := by
        induction w with
        | nil => exact Function.injective_id
        | cons a w ih => exact ih.comp (letters a)
      obtain ⟨w,c,hc⟩ := hSync
      obtain ⟨x,y,hne⟩ := exists_pair_ne Q
      exact (hne (eval_inj w ((hc x).trans (hc y).symm))).elim

end TruthMines.EDSUnitRigidity
