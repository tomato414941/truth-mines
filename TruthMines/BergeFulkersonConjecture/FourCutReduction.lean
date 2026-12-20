import TruthMines.BergeFulkersonConjecture.FourCutKempe

/-!
# Máčajová–Mazzuoccolo Cyclic `4`-Edge-Cut Reduction

This module formalizes the six strictly smaller shore-closure multigraphs (three `0`-vertex
pair-closures and three `2`-vertex dumbbell closures) on a non-trivial `4`-edge cut `(S, Sᶜ)`
(`4 ≤ S.card`, `4 ≤ Sᶜ.card`) of a `3`-edge-connected, non-trivial-`3`-cut-free loopless cubic
multigraph `G`, and combines them with `FourCutKempe.lean` to prove
`hasBergeFulkersonCover_of_fourEdgeCut`.
-/

namespace TruthMines.BergeFulkersonConjecture

open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-- Two `Fin n`-tuples with identical fiber cardinalities over a decidable codomain differ by a
permutation `σ : Equiv.Perm (Fin n)`. -/
lemma exists_perm_of_fiber_card_eq :
    ∀ {n : Nat} {α : Type} [DecidableEq α] (B T : Fin n → α),
      (∀ X : α, (Finset.univ.filter (fun i : Fin n => B i = X)).card =
        (Finset.univ.filter (fun k : Fin n => T k = X)).card) →
      ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, B (σ k) = T k
  | 0, _, _, _, _, _ => ⟨Equiv.refl _, fun k => Fin.elim0 k⟩
  | n + 1, α, _, B, T, hfib => by
    have hT0_pos : 0 < (Finset.univ.filter (fun k : Fin (n + 1) => T k = T 0)).card :=
      Finset.card_pos.mpr ⟨0, by simp⟩
    rw [← hfib (T 0)] at hT0_pos
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT0_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let B' : Fin (n + 1) → α := fun k => B (τ k)
    have hB'0 : B' 0 = T 0 := by simp [B', τ, hi₀]
    have hfib' : ∀ X : α,
        (Finset.univ.filter (fun k : Fin (n + 1) => B' k = X)).card =
          (Finset.univ.filter (fun k : Fin (n + 1) => T k = X)).card := by
      intro X
      rw [← hfib X]
      refine Finset.card_bij (fun k _ => τ k) ?_ ?_ ?_
      · intro k hk; simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact τ.injective h
      · intro j hj
        refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, τ.apply_symm_apply] at hj ⊢
        exact hj
    have hfib_tail : ∀ X : α,
        (Finset.univ.filter (fun k : Fin n => B' k.succ = X)).card =
          (Finset.univ.filter (fun k : Fin n => T k.succ = X)).card := by
      intro X
      have split_succ : ∀ F : Fin (n + 1) → α,
          (Finset.univ.filter (fun k : Fin (n + 1) => F k = X)).card =
            (if F 0 = X then 1 else 0) +
              (Finset.univ.filter (fun k : Fin n => F k.succ = X)).card := by
        intro F
        have hsum : ∀ {m : Nat} [Fintype (Fin m)] (P : Fin m → Prop) [DecidablePred P],
            (Finset.univ.filter P).card = ∑ k : Fin m, if P k then 1 else 0 := by
          intro m _ P _; simp [Finset.sum_boole]
        rw [hsum, hsum, Fin.sum_univ_succ]
      have h1 := split_succ B'
      have h2 := split_succ T
      have h3 := hfib' X
      rw [hB'0] at h1
      omega
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_fiber_card_eq (fun k : Fin n => B' k.succ)
      (fun k : Fin n => T k.succ) hfib_tail
    let liftF : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases 0 (fun k => (σ₀ k).succ)
    let liftInv : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases 0 (fun k => (σ₀.symm k).succ)
    have hleft : Function.LeftInverse liftInv liftF := by
      intro k; refine Fin.cases ?_ ?_ k
      · rfl
      · intro j; simp [liftF, liftInv]
    have hright : Function.RightInverse liftInv liftF := by
      intro k; refine Fin.cases ?_ ?_ k
      · rfl
      · intro j; simp [liftF, liftInv]
    let σ_lift : Equiv.Perm (Fin (n + 1)) := ⟨liftF, liftInv, hleft, hright⟩
    refine ⟨σ_lift.trans τ, fun k => ?_⟩
    refine Fin.cases ?_ ?_ k
    · change B' 0 = T 0; exact hB'0
    · intro j; change B' (σ₀ j).succ = T j.succ; exact hσ₀ j

/-- Any graph where every nonempty proper vertex cut has at least `2` cut edges is bridgeless. -/
lemma isBridgeless_of_two_le_cutEdges
    {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    {H : OrientedGraph W F}
    (h2ec : ∀ T : Finset W, T.Nonempty → Tᶜ.Nonempty → 2 ≤ (cutEdges H T).card) :
    IsBridgeless H := by
  intro T e₀ hcr
  have he₀ : e₀ ∈ cutEdges H T := (mem_cutEdges_iff H T e₀).mpr hcr
  have hT_ne : T.Nonempty := by
    rcases hcr with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact ⟨H.src e₀, hs⟩
    · exact ⟨H.dst e₀, hd⟩
  have hTc_ne : Tᶜ.Nonempty := by
    rcases hcr with ⟨_, hd⟩ | ⟨hs, _⟩
    · exact ⟨H.dst e₀, Finset.mem_compl.mpr hd⟩
    · exact ⟨H.src e₀, Finset.mem_compl.mpr hs⟩
  have hge2 := h2ec T hT_ne hTc_ne
  have hpos : 0 < ((cutEdges H T).erase e₀).card := by
    rw [Finset.card_erase_of_mem he₀]; omega
  obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_erase.mp he' with ⟨hne, hmem⟩
  exact ⟨e', hne, (mem_cutEdges_iff H T e').mp hmem⟩

/-- On a `4`-edge cut `(S, Sᶜ)` with `4 ≤ S.card` and `4 ≤ Sᶜ.card` in a `3`-edge-connected
loopless cubic multigraph with no non-trivial `3`-edge cuts, the four shore endpoints in `S` are
pairwise distinct. -/
theorem fourCutEndpoints_injective
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3ec : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → 3 ≤ (cutEdges G X).card)
    (hno3 : ∀ X : Finset V, (cutEdges G X).card = 3 → X.card ≤ 1 ∨ Xᶜ.card ≤ 1)
    {S : Finset V} (hS4 : 4 ≤ S.card) (hSc4 : 4 ≤ Sᶜ.card)
    {e : Fin 4 → E} (hinj : Function.Injective e)
    (hcut_eq : cutEdges G S = Finset.univ.image e) :
    Function.Injective (fun r : Fin 4 =>
      cutShoreEndpoint G S (e r) (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r))) := by
  intro r₁ r₂ hend_eq
  by_contra hne
  have her1 : e r₁ ∈ cutEdges G S := by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r₁)
  have her2 : e r₂ ∈ cutEdges G S := by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r₂)
  let u₀ := cutShoreEndpoint G S (e r₁) her1
  let v₀ : V := u₀.1
  have hv₀S : v₀ ∈ S := u₀.2
  have hinc1 : e r₁ ∈ incidentEdges G v₀ := cutShoreEndpoint_mem_incidentEdges G S (e r₁) her1
  have hinc2 : e r₂ ∈ incidentEdges G v₀ := by
    have h := cutShoreEndpoint_mem_incidentEdges G S (e r₂) her2
    rwa [← congrArg Subtype.val hend_eq] at h
  have he12_ne : e r₁ ≠ e r₂ := hinj.ne hne
  -- Let `S' = S.erase v₀`; show `(cutEdges G S').card ≤ 3`
  let S' : Finset V := S.erase v₀
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv₀S
  have hS'c_card : S'ᶜ.card = Sᶜ.card + 1 := by
    have htot := Finset.card_add_card_compl S
    have htot' := Finset.card_add_card_compl S'
    omega
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS'c_ne : S'ᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg_v0 : (incidentEdges G v₀).card = 3 := Finset.card_eq_three.mpr (hcubic.2 v₀)
  -- Every edge in `cutEdges G S'` belongs to `(cutEdges G S \ {e r₁, e r₂}) ∪ ((incidentEdges G v₀ \ {e r₁})\ {e r₂})`
  have hsub_cut :
      cutEdges G S' ⊆
        ((cutEdges G S).erase (e r₁)).erase (e r₂) ∪
          ((incidentEdges G v₀).erase (e r₁)).erase (e r₂) := by
    intro f hf
    have hcr' : CrossesCut G S' f := (mem_cutEdges_iff G S' f).mp hf
    by_cases hf_inc : f ∈ incidentEdges G v₀
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_inc⟩⟩)
      · rintro rfl
        -- `e r₂ ∈ cutEdges G S` and is incident to `v₀ ∈ S`, so its other endpoint is in `Sᶜ ⊆ S'ᶜ`!
        rcases (mem_cutEdges_iff G S (e r₂)).mp her2 with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · rw [incidentEdges, Finset.mem_filter] at hinc2
          have hsv0 : G.src (e r₂) = v₀ := hinc2.2.resolve_left (fun h => hd_notS (h ▸ hv₀S))
          rcases hcr' with ⟨hs', _⟩ | ⟨_, hd'⟩
          · exact (Finset.mem_erase.mp hs').1 hsv0
          · exact hd_notS (Finset.erase_subset v₀ S hd')
        · rw [incidentEdges, Finset.mem_filter] at hinc2
          have hdv0 : G.dst (e r₂) = v₀ := hinc2.2.resolve_right (fun h => hs_notS (h ▸ hv₀S))
          rcases hcr' with ⟨hs', _⟩ | ⟨_, hd'⟩
          · exact hs_notS (Finset.erase_subset v₀ S hs')
          · exact (Finset.mem_erase.mp hd').1 hdv0
      · rintro rfl
        rcases (mem_cutEdges_iff G S (e r₁)).mp her1 with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · rw [incidentEdges, Finset.mem_filter] at hinc1
          have hsv0 : G.src (e r₁) = v₀ := hinc1.2.resolve_left (fun h => hd_notS (h ▸ hv₀S))
          rcases hcr' with ⟨hs', _⟩ | ⟨_, hd'⟩
          · exact (Finset.mem_erase.mp hs').1 hsv0
          · exact hd_notS (Finset.erase_subset v₀ S hd')
        · rw [incidentEdges, Finset.mem_filter] at hinc1
          have hdv0 : G.dst (e r₁) = v₀ := hinc1.2.resolve_right (fun h => hs_notS (h ▸ hv₀S))
          rcases hcr' with ⟨hs', _⟩ | ⟨_, hd'⟩
          · exact hs_notS (Finset.erase_subset v₀ S hs')
          · exact (Finset.mem_erase.mp hd').1 hdv0
    · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
      · exact fun h => hf_inc (h ▸ hinc2)
      · exact fun h => hf_inc (h ▸ hinc1)
      · rw [mem_cutEdges_iff]
        have hs_ne : G.src f ≠ v₀ := fun h =>
          hf_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
        have hd_ne : G.dst f ≠ v₀ := fun h =>
          hf_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        rcases hcr' with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
        · exact Or.inl ⟨Finset.erase_subset v₀ S hs', fun hdS => hd' (Finset.mem_erase.mpr ⟨hd_ne, hdS⟩)⟩
        · exact Or.inr ⟨fun hsS => hs' (Finset.mem_erase.mpr ⟨hs_ne, hsS⟩), Finset.erase_subset v₀ S hd'⟩
  have hcut4 : (cutEdges G S).card = 4 := by
    rw [hcut_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard1 : (((cutEdges G S).erase (e r₁)).erase (e r₂)).card = 2 := by
    have hm2 : e r₂ ∈ (cutEdges G S).erase (e r₁) := Finset.mem_erase.mpr ⟨he12_ne.symm, her2⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem her1, hcut4]
  have hcard2 : (((incidentEdges G v₀).erase (e r₁)).erase (e r₂)).card = 1 := by
    have hm2 : e r₂ ∈ (incidentEdges G v₀).erase (e r₁) := Finset.mem_erase.mpr ⟨he12_ne.symm, hinc2⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hinc1, hdeg_v0]
  have hle3 : (cutEdges G S').card ≤ 3 := by
    calc (cutEdges G S').card
        ≤ (((cutEdges G S).erase (e r₁)).erase (e r₂) ∪
            ((incidentEdges G v₀).erase (e r₁)).erase (e r₂)).card := Finset.card_le_card hsub_cut
      _ ≤ (((cutEdges G S).erase (e r₁)).erase (e r₂)).card +
            (((incidentEdges G v₀).erase (e r₁)).erase (e r₂)).card := Finset.card_union_le _ _
      _ = 3 := by rw [hcard1, hcard2]
  have hge3 : 3 ≤ (cutEdges G S').card := h3ec S' hS'_ne hS'c_ne
  have heq3 : (cutEdges G S').card = 3 := by omega
  rcases hno3 S' heq3 with h1 | h2 <;> omega

/-- Pair-closure shore multigraph on `{v : V // v ∈ S}`, adding two synthetic edges
`Sum.inr false = (u a, u b)` and `Sum.inr true = (u c, u d)` across the four shore endpoints. -/
def pairClosureGraph {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S}) (a b c d : Fin 4) :
    OrientedGraph {v : V // v ∈ S} ({f : E // f ∈ internalEdges G S} ⊕ Bool) where
  src
    | Sum.inl f => ⟨G.src f.1, (Finset.mem_filter.mp f.2).2.1⟩
    | Sum.inr false => u a
    | Sum.inr true => u c
  dst
    | Sum.inl f => ⟨G.dst f.1, (Finset.mem_filter.mp f.2).2.2⟩
    | Sum.inr false => u b
    | Sum.inr true => u d

lemma inr_mem_incidentEdges_pairClosureGraph_iff
    {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S})
    (a b c d : Fin 4) ( flag : Bool ) (v : {v : V // v ∈ S}) :
    Sum.inr flag ∈ incidentEdges (pairClosureGraph G S u a b c d) v ↔
      (if flag then u d = v ∨ u c = v else u b = v ∨ u a = v) := by
  rw [incidentEdges, Finset.mem_filter]
  cases flag <;> simp [pairClosureGraph]

theorem pairClosureGraph_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {S : Finset V} {e : Fin 4 → E}
    (hinj_e : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    (hinj_u : Function.Injective u)
    {a b c d : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    IsLooplessCubic (pairClosureGraph G S u a b c d) := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hall4 : ∀ r : Fin 4, r = a ∨ r = b ∨ r = c ∨ r = d := by
    intro r
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
    have hm : r ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ r
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  refine isLooplessCubic_of_card_incidentEdges ?_ ?_
  · rintro (f | (_ | _))
    · exact fun h => hcubic.1 f.1 (congrArg Subtype.val h)
    · exact hinj_u.ne hab
    · exact hinj_u.ne hcd
  · intro v
    have her_cut : ∀ r : Fin 4, e r ∈ cutEdges G S :=
      fun r => by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
    have hbij : (incidentEdges (pairClosureGraph G S u a b c d) v).card =
        (incidentEdges G v.1).card := by
      refine Finset.card_bij
        (fun x _ => match x with
          | Sum.inl f => f.1
          | Sum.inr false => if v = u a then e a else e b
          | Sum.inr true => if v = u c then e c else e d) ?_ ?_ ?_
      · intro x hx
        cases x with
        | inl f =>
          rw [incidentEdges, Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa only [pairClosureGraph, Subtype.ext_iff] using hx.2
        | inr flag =>
          rw [inr_mem_incidentEdges_pairClosureGraph_iff] at hx
          cases flag
          · dsimp at hx ⊢
            rcases hx with hv | hv
            · have hva : v ≠ u a := by rw [← hv]; exact hinj_u.ne hab.symm
              simp only [hva, ↓reduceIte]
              have h := cutShoreEndpoint_mem_incidentEdges G S (e b) (her_cut b)
              rwa [← hu_def b, hv] at h
            · rw [← hv]; simp only [↓reduceIte]
              have h := cutShoreEndpoint_mem_incidentEdges G S (e a) (her_cut a)
              rwa [← hu_def a] at h
          · dsimp at hx ⊢
            rcases hx with hv | hv
            · have hvc : v ≠ u c := by rw [← hv]; exact hinj_u.ne hcd.symm
              simp only [hvc, ↓reduceIte]
              have h := cutShoreEndpoint_mem_incidentEdges G S (e d) (her_cut d)
              rwa [← hu_def d, hv] at h
            · rw [← hv]; simp only [↓reduceIte]
              have h := cutShoreEndpoint_mem_incidentEdges G S (e c) (her_cut c)
              rwa [← hu_def c] at h
      · intro x₁ hx₁ x₂ hx₂ heq
        have not_cut_of_int : ∀ f : {f // f ∈ internalEdges G S}, f.1 ∉ cutEdges G S := by
          intro f
          rcases edge_trichotomy_of_cut G S f.1 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact h
          · exact False.elim (h f.2)
          · exact False.elim (h f.2)
        cases x₁ with
        | inl f₁ =>
          cases x₂ with
          | inl f₂ => exact congrArg Sum.inl (Subtype.ext heq)
          | inr fl₂ =>
            exfalso
            cases fl₂ <;> dsimp at heq <;> split_ifs at heq <;>
              exact not_cut_of_int f₁ (heq ▸ her_cut _)
        | inr fl₁ =>
          cases x₂ with
          | inl f₂ =>
            exfalso
            cases fl₁ <;> dsimp at heq <;> split_ifs at heq <;>
              exact not_cut_of_int f₂ (heq.symm ▸ her_cut _)
          | inr fl₂ =>
            cases fl₁ <;> cases fl₂
            · rfl
            · exfalso
              dsimp at heq
              split_ifs at heq
              · exact hac (hinj_e heq)
              · exact had (hinj_e heq)
              · exact hbc (hinj_e heq)
              · exact hbd (hinj_e heq)
            · exfalso
              dsimp at heq
              split_ifs at heq
              · exact hac (hinj_e heq.symm)
              · exact hbc (hinj_e heq.symm)
              · exact had (hinj_e heq.symm)
              · exact hbd (hinj_e heq.symm)
            · rfl
      · intro g hg
        by_cases hg_int : g ∈ internalEdges G S
        · refine ⟨Sum.inl ⟨g, hg_int⟩, ?_, rfl⟩
          rw [incidentEdges, Finset.mem_filter] at hg ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa only [pairClosureGraph, Subtype.ext_iff] using hg.2
        · have hg_cut : g ∈ cutEdges G S :=
            (Finset.mem_union.mp (incidentEdges_subset_shoreEdges G v.2 hg)).resolve_left hg_int
          have hv_ep := eq_cutShoreEndpoint_of_mem_incidentEdges G S v hg_cut hg
          rw [hcut_eq, Finset.mem_image] at hg_cut
          rcases hg_cut with ⟨r, _, hrg⟩
          have hvu : v = u r := by
            rw [hu_def r]
            subst hrg
            exact hv_ep
          rcases hall4 r with hr | hr | hr | hr
          · subst hr; subst hrg
            refine ⟨Sum.inr false, ?_, by simp [hvu]⟩
            rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu]
          · subst hr; subst hrg
            have hva : v ≠ u a := by rw [hvu]; exact hinj_u.ne hab.symm
            refine ⟨Sum.inr false, ?_, by simp [hva]⟩
            rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu]
          · subst hr; subst hrg
            refine ⟨Sum.inr true, ?_, by simp [hvu]⟩
            rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu]
          · subst hr; subst hrg
            have hvc : v ≠ u c := by rw [hvu]; exact hinj_u.ne hcd.symm
            refine ⟨Sum.inr true, ?_, by simp [hvc]⟩
            rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu]
    have hdeg_v : (incidentEdges G v.1).card = 3 := Finset.card_eq_three.mpr (hcubic.2 v.1)
    rw [hbij, hdeg_v]

theorem pairClosureGraph_isBridgeless
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    (h3ec : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → 3 ≤ (cutEdges G X).card)
    (hno3 : ∀ X : Finset V, (cutEdges G X).card = 3 → X.card ≤ 1 ∨ Xᶜ.card ≤ 1)
    {S : Finset V} (hSc4 : 4 ≤ Sᶜ.card)
    {e : Fin 4 → E} (hinj_e : Function.Injective e)
    (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    (hinj_u : Function.Injective u)
    {a b c d : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    IsBridgeless (pairClosureGraph G S u a b c d) := by
  classical
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  let H := pairClosureGraph G S u a b c d
  apply isBridgeless_of_two_le_cutEdges
  -- Helper comparing `(cutEdges G (W.image Subtype.val)).card` and `(cutEdges H W).card` for any `W ⊆ S`
  have cut_formula : ∀ W : Finset {v : V // v ∈ S},
      (cutEdges G (W.image Subtype.val)).card =
        ((cutEdges H W).filter (fun x => ∃ f, x = Sum.inl f)).card +
          (Finset.univ.filter (fun r : Fin 4 => u r ∈ W)).card := by
    intro W
    let WV : Finset V := W.image Subtype.val
    have hmem_WV : ∀ z : {v : V // v ∈ S}, z.1 ∈ WV ↔ z ∈ W := by
      intro z; simp only [WV, Finset.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => Subtype.ext heq ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
    have hnot_WV : ∀ {z : V}, z ∉ S → z ∉ WV := by
      intro z hz hmem
      rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩; exact hz y.2
    -- Partition `cutEdges G WV` into `cutEdges G WV ∩ internalEdges G S` and `cutEdges G WV ∩ cutEdges G S`
    have hsub_sh : cutEdges G WV ⊆ internalEdges G S ∪ cutEdges G S := by
      intro f hf
      rcases edge_trichotomy_of_cut G S f with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
      · exact Finset.mem_union_left _ h1
      · exfalso
        rw [internalEdges, Finset.mem_filter] at h2
        have hs : G.src f ∉ WV := hnot_WV (Finset.mem_compl.mp h2.2.1)
        have hd : G.dst f ∉ WV := hnot_WV (Finset.mem_compl.mp h2.2.2)
        rcases (mem_cutEdges_iff G WV f).mp hf with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
      · exact Finset.mem_union_right _ h3
    have hdisj_ic : Disjoint (internalEdges G S) (cutEdges G S) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      rcases edge_trichotomy_of_cut G S f with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
      · exact hno h2
      · exact hno h1
      · exact hno h1
    have hsplit : cutEdges G WV =
        (cutEdges G WV ∩ internalEdges G S) ∪ (cutEdges G WV ∩ cutEdges G S) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hf => ?_, fun h => h.elim And.left And.left⟩
      rcases Finset.mem_union.mp (hsub_sh hf) with h1 | h2
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h2⟩
    have hdisj_parts : Disjoint (cutEdges G WV ∩ internalEdges G S) (cutEdges G WV ∩ cutEdges G S) :=
      hdisj_ic.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hsplit, Finset.card_union_of_disjoint hdisj_parts]
    congr 1
    · refine Finset.card_bij
        (fun f hf => (Sum.inl ⟨f, (Finset.mem_inter.mp hf).2⟩ : {x // x ∈ internalEdges G S} ⊕ Bool))
        ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hcutW, hintS⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ⟨f, hintS⟩, rfl⟩
        rw [mem_cutEdges_iff] at hcutW ⊢
        dsimp [CrossesCut, H, pairClosureGraph]
        rwa [← hmem_WV, ← hmem_WV]
      · intro f₁ _ f₂ _ h
        exact congrArg Subtype.val (Sum.inl.inj h)
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx with ⟨hx_cut, f, rfl⟩
        refine ⟨f.1, Finset.mem_inter.mpr ⟨?_, f.2⟩, rfl⟩
        rw [mem_cutEdges_iff] at hx_cut ⊢
        dsimp [CrossesCut, H, pairClosureGraph] at hx_cut ⊢
        rwa [← hmem_WV, ← hmem_WV] at hx_cut
    · refine Finset.card_bij (fun f _ => fourCutIndex e f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hcutW, hcutS⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have he_eq := apply_fourCutIndex_of_mem_cutEdges hcut_eq hcutS
        have hr_def := hu_def (fourCutIndex e f)
        rw [hr_def]
        have hep_eq :
            cutShoreEndpoint G S (e (fourCutIndex e f))
              (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) =
            cutShoreEndpoint G S f hcutS := by
          apply Subtype.ext
          dsimp [cutShoreEndpoint]
          simp only [he_eq]
        rw [hep_eq, ← hmem_WV]
        dsimp [cutShoreEndpoint]
        rcases (mem_cutEdges_iff G S f).mp hcutS with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · simp only [hsS, ↓reduceDIte]
          have hd_notW : G.dst f ∉ WV := hnot_WV hd_notS
          rcases (mem_cutEdges_iff G WV f).mp hcutW with ⟨hsW, _⟩ | ⟨_, hdW⟩
          · exact hsW
          · exact False.elim (hd_notW hdW)
        · simp only [hs_notS, ↓reduceDIte]
          have hs_notW : G.src f ∉ WV := hnot_WV hs_notS
          rcases (mem_cutEdges_iff G WV f).mp hcutW with ⟨hsW, _⟩ | ⟨_, hdW⟩
          · exact False.elim (hs_notW hsW)
          · exact hdW
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := apply_fourCutIndex_of_mem_cutEdges hcut_eq (Finset.mem_inter.mp hf₁).2
        have h2 := apply_fourCutIndex_of_mem_cutEdges hcut_eq (Finset.mem_inter.mp hf₂).2
        rw [← h1, ← h2, heq]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have her_cut : e r ∈ cutEdges G S := by
          rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
        refine ⟨e r, Finset.mem_inter.mpr ⟨?_, her_cut⟩, fourCutIndex_apply hinj_e r⟩
        rw [mem_cutEdges_iff]
        have hurW : (u r).1 ∈ WV := (hmem_WV (u r)).mpr hr
        rw [hu_def r] at hurW
        dsimp [cutShoreEndpoint] at hurW
        rcases (mem_cutEdges_iff G S (e r)).mp her_cut with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · simp only [hsS, ↓reduceDIte] at hurW
          exact Or.inl ⟨hurW, hnot_WV hd_notS⟩
        · simp only [hs_notS, ↓reduceDIte] at hurW
          exact Or.inr ⟨hnot_WV hs_notS, hurW⟩
  -- Also decompose `(cutEdges H W).card` into internal crossings + the `2` synthetic edges
  have cutH_formula : ∀ W : Finset {v : V // v ∈ S},
      (cutEdges H W).card =
        ((cutEdges H W).filter (fun x => ∃ f, x = Sum.inl f)).card +
          (if (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) then 1 else 0) +
          (if (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) then 1 else 0) := by
    intro W
    have hcr_f : CrossesCut H W (Sum.inr false) ↔ (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) := Iff.rfl
    have hcr_t : CrossesCut H W (Sum.inr true) ↔ (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) := Iff.rfl
    have hpart : cutEdges H W =
        (cutEdges H W).filter (fun x => ∃ f, x = Sum.inl f) ∪
          (cutEdges H W).filter (fun x => ∃ b, x = Sum.inr b) := by
      ext (f | b) <;> simp
    have hdisj : Disjoint
        ((cutEdges H W).filter (fun x => ∃ f, x = Sum.inl f))
        ((cutEdges H W).filter (fun x => ∃ b, x = Sum.inr b)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨f, rfl⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨b, hb⟩
      cases hb
    have hsynth : ((cutEdges H W).filter (fun x => ∃ b, x = Sum.inr b)) =
        (if (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) then {Sum.inr false} else ∅) ∪
          (if (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) then {Sum.inr true} else ∅) := by
      ext x
      simp only [Finset.mem_filter, mem_cutEdges_iff, Finset.mem_union]
      cases x with
      | inl f =>
        split_ifs <;> simp
      | inr b =>
        cases b
        · rw [hcr_f]; by_cases h1 : (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) <;>
            by_cases h2 : (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) <;> simp [h1, h2]
        · rw [hcr_t]; by_cases h1 : (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) <;>
            by_cases h2 : (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) <;> simp [h1, h2]
    have hsynth_disj : Disjoint
        (if (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) then ({Sum.inr false} : Finset ({f // f ∈ internalEdges G S} ⊕ Bool)) else ∅)
        (if (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) then {Sum.inr true} else ∅) := by
      split_ifs <;> simp
    have hcard_union : (cutEdges H W).card =
        ((cutEdges H W).filter (fun x => ∃ f, x = Sum.inl f)).card +
          ((cutEdges H W).filter (fun x => ∃ b, x = Sum.inr b)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_union_of_disjoint hdisj
    rw [hcard_union, hsynth, Finset.card_union_of_disjoint hsynth_disj, add_assoc]
    have hc1 : (if (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) then ({Sum.inr false} : Finset ({f // f ∈ internalEdges G S} ⊕ Bool)) else ∅).card =
        if (u a ∈ W ∧ u b ∉ W) ∨ (u a ∉ W ∧ u b ∈ W) then 1 else 0 := by split_ifs <;> simp
    have hc2 : (if (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) then ({Sum.inr true} : Finset ({f // f ∈ internalEdges G S} ⊕ Bool)) else ∅).card =
        if (u c ∈ W ∧ u d ∉ W) ∨ (u c ∉ W ∧ u d ∈ W) then 1 else 0 := by split_ifs <;> simp
    rw [hc1, hc2]
  have huniv4 : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
  have u_count : ∀ W : Finset {v : V // v ∈ S},
      (Finset.univ.filter (fun r : Fin 4 => u r ∈ W)).card =
        (if u a ∈ W then 1 else 0) + (if u b ∈ W then 1 else 0) +
          (if u c ∈ W then 1 else 0) + (if u d ∈ W then 1 else 0) := by
    intro W
    have hsum : (Finset.univ.filter (fun r : Fin 4 => u r ∈ W)).card =
        ∑ r ∈ ({a, b, c, d} : Finset (Fin 4)), if u r ∈ W then 1 else 0 := by
      rw [huniv4, Finset.sum_boole, Nat.cast_id]
    rw [hsum, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
    omega
  intro T hT_ne hTc_ne
  by_contra hlt2
  change ¬ 2 ≤ (cutEdges H T).card at hlt2
  have hWT : ∀ W : Finset {v : V // v ∈ S}, W.Nonempty →
      3 ≤ (cutEdges G (W.image Subtype.val)).card := by
    intro W ⟨z, hz⟩
    refine h3ec (W.image Subtype.val) ⟨z.1, Finset.mem_image_of_mem _ hz⟩ ?_
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    refine ⟨w, Finset.mem_compl.mpr ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩
    exact (Finset.mem_compl.mp hw) y.2
  have hG_T := hWT T hT_ne
  have hG_Tc := hWT Tᶜ hTc_ne
  have hH_Tc : (cutEdges H Tᶜ).card = (cutEdges H T).card := by rw [cutEdges_compl_eq]
  have fT := cut_formula T
  have fTc := cut_formula Tᶜ
  have cHT := cutH_formula T
  have cHTc := cutH_formula Tᶜ
  have uT := u_count T
  have uTc := u_count Tᶜ
  rw [uT] at fT
  rw [uTc] at fTc
  have mem_Tc : ∀ x : {v : V // v ∈ S}, (x ∈ Tᶜ) ↔ x ∉ T := fun _ => Finset.mem_compl
  simp only [mem_Tc] at fTc cHTc
  -- Case split on memberships `u a ∈ T`, `u b ∈ T`, `u c ∈ T`, `u d ∈ T`
  have hcard_ge2_of_two_mem : ∀ (r₁ r₂ : Fin 4), r₁ ≠ r₂ →
      ∀ (W : Finset {v : V // v ∈ S}), u r₁ ∈ W → u r₂ ∈ W →
        2 ≤ (W.image Subtype.val).card := by
    intro r₁ r₂ hr12 W h1 h2
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.one_lt_card.mpr ⟨u r₁, h1, u r₂, h2, hinj_u.ne hr12⟩
  have hcompl_ge2 : ∀ (W : Finset {v : V // v ∈ S}), 2 ≤ (W.image Subtype.val)ᶜ.card := by
    intro W
    have hsub : Sᶜ ⊆ (W.image Subtype.val)ᶜ := by
      intro x hx
      rw [Finset.mem_compl] at hx ⊢
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩
      exact hx y.2
    have := Finset.card_le_card hsub
    omega
  by_cases ha : u a ∈ T <;> by_cases hb : u b ∈ T <;>
    by_cases hc : u c ∈ T <;> by_cases hd : u d ∈ T
  all_goals
    simp only [ha, hb, hc, hd, not_true_eq_false, not_false_eq_true, ↓reduceIte] at fT fTc cHT cHTc
    try dsimp at cHT cHTc
  -- Eliminate all arithmetic contradictions directly, and use `hno3` on the two `(intCross = 1, cut = 3)` branches!
  · omega
  · omega
  · omega
  · -- `u a ∈ T, u b ∈ T, u c ∉ T, u d ∉ T`
    have heq3 : (cutEdges G (T.image Subtype.val)).card = 3 := by omega
    have h1 := hcard_ge2_of_two_mem a b hab T ha hb
    have h2 := hcompl_ge2 T
    rcases hno3 (T.image Subtype.val) heq3 with hle | hle <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · -- `u a ∉ T, u b ∉ T, u c ∈ T, u d ∈ T`
    have heq3 : (cutEdges G (T.image Subtype.val)).card = 3 := by omega
    have h1 := hcard_ge2_of_two_mem c d hcd T hc hd
    have h2 := hcompl_ge2 T
    rcases hno3 (T.image Subtype.val) heq3 with hle | hle <;> omega
  · omega
  · omega
  · omega

theorem exists_shoreSixCover_of_pairClosureGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {S : Finset V} {e : Fin 4 → E}
    (hinj_e : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    (hinj_u : Function.Injective u)
    {a b c d k : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hatom : (fourCutAtom k).1 = {a, b} ∧ (fourCutAtom k).2 = {c, d})
    (hcov : HasBergeFulkersonCover (pairClosureGraph G S u a b c d)) :
    ∃ MS : Fin 6 → Finset E,
      IsShoreSixCover G S MS ∧
      (ShoreHasType e MS 0 0 ∨ ShoreHasType e MS 0 k ∨ ShoreHasType e MS k k) := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  rcases hcov with ⟨MH, hMH_one, hMH_cov⟩
  let H := pairClosureGraph G S u a b c d
  have her_cut : ∀ r : Fin 4, e r ∈ cutEdges G S :=
    fun r => by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
  have not_cut_of_int : ∀ {f : E}, f ∈ internalEdges G S → f ∉ cutEdges G S := by
    intro f hf
    rcases edge_trichotomy_of_cut G S f with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h
    · exact False.elim (h hf)
    · exact False.elim (h hf)
  have huniv4 : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
  have hall4 : ∀ r : Fin 4, r = a ∨ r = b ∨ r = c ∨ r = d := by
    intro r
    have hm : r ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv4]; exact Finset.mem_univ r
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  let intPart : Fin 6 → Finset E := fun i =>
    Finset.univ.filter (fun f : E =>
      ∃ h : f ∈ internalEdges G S, (Sum.inl ⟨f, h⟩ : {x // x ∈ internalEdges G S} ⊕ Bool) ∈ MH i)
  let MS : Fin 6 → Finset E := fun i =>
    intPart i ∪
      (if Sum.inr false ∈ MH i then ({e a, e b} : Finset E) else ∅) ∪
      (if Sum.inr true ∈ MH i then ({e c, e d} : Finset E) else ∅)
  have hMS_int_iff : ∀ (i : Fin 6) {f : E} (hf : f ∈ internalEdges G S),
      f ∈ MS i ↔ (Sum.inl ⟨f, hf⟩ : {x // x ∈ internalEdges G S} ⊕ Bool) ∈ MH i := by
    intro i f hf
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨_, hm⟩ | h1) | h2)
      · exact hm
      · exfalso
        split_ifs at h1 with hif
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> exact not_cut_of_int hf (her_cut _)
        · exact Finset.notMem_empty f h1
      · exfalso
        split_ifs at h2 with hif
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> exact not_cut_of_int hf (her_cut _)
        · exact Finset.notMem_empty f h2
    · intro hm; exact Or.inl (Or.inl ⟨hf, hm⟩)
  have hMS_cut_ab : ∀ (i : Fin 6) {r : Fin 4}, (r = a ∨ r = b) →
      (e r ∈ MS i ↔ Sum.inr false ∈ MH i) := by
    intro i r hr
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hint, _⟩ | h1) | h2)
      · exact False.elim (not_cut_of_int hint (her_cut r))
      · by_cases hif : Sum.inr false ∈ MH i
        · exact hif
        · simp only [hif, ↓reduceIte, Finset.notMem_empty] at h1
      · exfalso
        split_ifs at h2 with hif
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases hr with rfl | rfl <;> rcases h2 with heq | heq
          · exact hac (hinj_e heq)
          · exact had (hinj_e heq)
          · exact hbc (hinj_e heq)
          · exact hbd (hinj_e heq)
        · exact Finset.notMem_empty _ h2
    · intro hm
      refine Or.inl (Or.inr ?_)
      simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      rcases hr with rfl | rfl <;> simp
  have hMS_cut_cd : ∀ (i : Fin 6) {r : Fin 4}, (r = c ∨ r = d) →
      (e r ∈ MS i ↔ Sum.inr true ∈ MH i) := by
    intro i r hr
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hint, _⟩ | h1) | h2)
      · exact False.elim (not_cut_of_int hint (her_cut r))
      · exfalso
        split_ifs at h1 with hif
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases hr with rfl | rfl <;> rcases h1 with heq | heq
          · exact hac (hinj_e heq.symm)
          · exact hbc (hinj_e heq.symm)
          · exact had (hinj_e heq.symm)
          · exact hbd (hinj_e heq.symm)
        · exact Finset.notMem_empty _ h1
      · by_cases hif : Sum.inr true ∈ MH i
        · exact hif
        · simp only [hif, ↓reduceIte, Finset.notMem_empty] at h2
    · intro hm
      refine Or.inr ?_
      simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      rcases hr with rfl | rfl <;> simp
  have hMS_cover : IsShoreSixCover G S MS := by
    refine ⟨?_, ?_, ?_⟩
    · intro i f hf
      simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨hint, _⟩ | h1) | h2)
      · exact Finset.mem_union_left _ hint
      · split_ifs at h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> exact Finset.mem_union_right _ (her_cut _)
        · exact False.elim (Finset.notMem_empty f h1)
      · split_ifs at h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> exact Finset.mem_union_right _ (her_cut _)
        · exact False.elim (Finset.notMem_empty f h2)
    · intro i v hv
      have hbij : (incidentEdges G v ∩ MS i).card =
          (incidentEdges H ⟨v, hv⟩ ∩ MH i).card := by
        refine Finset.card_bij
          (fun f _ =>
            if hint : f ∈ internalEdges G S then Sum.inl ⟨f, hint⟩
            else if fourCutIndex e f = a ∨ fourCutIndex e f = b then Sum.inr false
            else Sum.inr true) ?_ ?_ ?_
        · intro f hf
          rcases Finset.mem_inter.mp hf with ⟨hinc, hfM⟩
          by_cases hint : f ∈ internalEdges G S
          · simp only [hint, ↓reduceDIte]
            refine Finset.mem_inter.mpr ⟨?_, (hMS_int_iff i hint).mp hfM⟩
            rw [incidentEdges, Finset.mem_filter] at hinc ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [H, pairClosureGraph, Subtype.ext_iff] using hinc.2
          · simp only [hint, ↓reduceDIte]
            have hf_cut : f ∈ cutEdges G S :=
              (Finset.mem_union.mp (incidentEdges_subset_shoreEdges G hv hinc)).resolve_left hint
            have hfe := apply_fourCutIndex_of_mem_cutEdges hcut_eq hf_cut
            let r := fourCutIndex e f
            have hrf : e r = f := hfe
            have hv_ep := eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hv⟩ hf_cut hinc
            have hvu : (⟨v, hv⟩ : {x // x ∈ S}) = u r := by
              rw [hu_def r]
              apply Subtype.ext
              have := congrArg Subtype.val hv_ep
              dsimp [cutShoreEndpoint] at this ⊢
              simpa only [hrf] using this
            rcases hall4 r with hr | hr | hr | hr
            · have hcond : r = a ∨ r = b := Or.inl hr
              simp only [r] at hcond
              simp only [hcond, ↓reduceIte]
              rw [← hrf] at hfM
              refine Finset.mem_inter.mpr ⟨?_, (hMS_cut_ab i (Or.inl hr)).mp hfM⟩
              rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu, hr]
            · have hcond : r = a ∨ r = b := Or.inr hr
              simp only [r] at hcond
              simp only [hcond, ↓reduceIte]
              rw [← hrf] at hfM
              refine Finset.mem_inter.mpr ⟨?_, (hMS_cut_ab i (Or.inr hr)).mp hfM⟩
              rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu, hr]
            · have hcond : ¬ (r = a ∨ r = b) := by rw [hr]; exact not_or.mpr ⟨hac.symm, hbc.symm⟩
              simp only [r] at hcond
              simp only [hcond, ↓reduceIte]
              rw [← hrf] at hfM
              refine Finset.mem_inter.mpr ⟨?_, (hMS_cut_cd i (Or.inl hr)).mp hfM⟩
              rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu, hr]
            · have hcond : ¬ (r = a ∨ r = b) := by rw [hr]; exact not_or.mpr ⟨had.symm, hbd.symm⟩
              simp only [r] at hcond
              simp only [hcond, ↓reduceIte]
              rw [← hrf] at hfM
              refine Finset.mem_inter.mpr ⟨?_, (hMS_cut_cd i (Or.inr hr)).mp hfM⟩
              rw [inr_mem_incidentEdges_pairClosureGraph_iff]; simp [hvu, hr]
        · intro f₁ hf₁ f₂ hf₂ heq
          rcases Finset.mem_inter.mp hf₁ with ⟨hinc1, _⟩
          rcases Finset.mem_inter.mp hf₂ with ⟨hinc2, _⟩
          by_cases h1 : f₁ ∈ internalEdges G S <;> by_cases h2 : f₂ ∈ internalEdges G S
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (Sum.inl.inj heq)
          · simp only [h1, h2, ↓reduceDIte] at heq
            split_ifs at heq
          · simp only [h1, h2, ↓reduceDIte] at heq
            split_ifs at heq
          · -- Both `f₁, f₂ ∈ cutEdges G S` and both incident to `⟨v, hv⟩ ∈ S` => `f₁ = f₂` because `u` is injective!
            have hc1 : f₁ ∈ cutEdges G S :=
              (Finset.mem_union.mp (incidentEdges_subset_shoreEdges G hv hinc1)).resolve_left h1
            have hc2 : f₂ ∈ cutEdges G S :=
              (Finset.mem_union.mp (incidentEdges_subset_shoreEdges G hv hinc2)).resolve_left h2
            have he1 := apply_fourCutIndex_of_mem_cutEdges hcut_eq hc1
            have he2 := apply_fourCutIndex_of_mem_cutEdges hcut_eq hc2
            have hv1 := eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hv⟩ hc1 hinc1
            have hv2 := eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hv⟩ hc2 hinc2
            have hu1 : u (fourCutIndex e f₁) = ⟨v, hv⟩ := by
              rw [hu_def]; apply Subtype.ext
              have := congrArg Subtype.val hv1
              dsimp [cutShoreEndpoint] at this ⊢; simpa only [he1] using this.symm
            have hu2 : u (fourCutIndex e f₂) = ⟨v, hv⟩ := by
              rw [hu_def]; apply Subtype.ext
              have := congrArg Subtype.val hv2
              dsimp [cutShoreEndpoint] at this ⊢; simpa only [he2] using this.symm
            have hidx : fourCutIndex e f₁ = fourCutIndex e f₂ := hinj_u (hu1.trans hu2.symm)
            rw [← he1, ← he2, hidx]
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hincY, hyM⟩
          cases y with
          | inl f =>
            refine ⟨f.1, Finset.mem_inter.mpr ⟨?_, (hMS_int_iff i f.2).mpr hyM⟩, by simp [f.2]⟩
            rw [incidentEdges, Finset.mem_filter] at hincY ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [H, pairClosureGraph, Subtype.ext_iff] using hincY.2
          | inr flag =>
            rw [inr_mem_incidentEdges_pairClosureGraph_iff] at hincY
            cases flag
            · dsimp at hincY
              rcases hincY with hub | hua
              · have hnot : e b ∉ internalEdges G S := fun h => not_cut_of_int h (her_cut b)
                refine ⟨e b, Finset.mem_inter.mpr ⟨?_, (hMS_cut_ab i (Or.inr rfl)).mpr hyM⟩, ?_⟩
                · have h := cutShoreEndpoint_mem_incidentEdges G S (e b) (her_cut b)
                  rw [← hu_def b, hub] at h; exact h
                · simp [hnot, fourCutIndex_apply hinj_e b]
              · have hnot : e a ∉ internalEdges G S := fun h => not_cut_of_int h (her_cut a)
                refine ⟨e a, Finset.mem_inter.mpr ⟨?_, (hMS_cut_ab i (Or.inl rfl)).mpr hyM⟩, ?_⟩
                · have h := cutShoreEndpoint_mem_incidentEdges G S (e a) (her_cut a)
                  rw [← hu_def a, hua] at h; exact h
                · simp [hnot, fourCutIndex_apply hinj_e a]
            · dsimp at hincY
              rcases hincY with hud | huc
              · have hnot : e d ∉ internalEdges G S := fun h => not_cut_of_int h (her_cut d)
                refine ⟨e d, Finset.mem_inter.mpr ⟨?_, (hMS_cut_cd i (Or.inr rfl)).mpr hyM⟩, ?_⟩
                · have h := cutShoreEndpoint_mem_incidentEdges G S (e d) (her_cut d)
                  rw [← hu_def d, hud] at h; exact h
                · simp [hnot, fourCutIndex_apply hinj_e d, had.symm, hbd.symm]
              · have hnot : e c ∉ internalEdges G S := fun h => not_cut_of_int h (her_cut c)
                refine ⟨e c, Finset.mem_inter.mpr ⟨?_, (hMS_cut_cd i (Or.inl rfl)).mpr hyM⟩, ?_⟩
                · have h := cutShoreEndpoint_mem_incidentEdges G S (e c) (her_cut c)
                  rw [← hu_def c, huc] at h; exact h
                · simp [hnot, fourCutIndex_apply hinj_e c, hac.symm, hbc.symm]
      rw [hbij, hMH_one i ⟨v, hv⟩]
    · intro f hf
      rw [shoreEdges, Finset.mem_union] at hf
      rcases hf with hint | hcut
      · simpa [hMS_int_iff _ hint] using hMH_cov (Sum.inl ⟨f, hint⟩)
      · rw [hcut_eq, Finset.mem_image] at hcut
        rcases hcut with ⟨r, _, rfl⟩
        rcases hall4 r with hr | hr | hr | hr
        · simpa [hMS_cut_ab _ (Or.inl hr)] using hMH_cov (Sum.inr false)
        · simpa [hMS_cut_ab _ (Or.inr hr)] using hMH_cov (Sum.inr false)
        · simpa [hMS_cut_cd _ (Or.inl hr)] using hMH_cov (Sum.inr true)
        · simpa [hMS_cut_cd _ (Or.inr hr)] using hMH_cov (Sum.inr true)
  -- Classify the boundary type of `MS` into `(0, 0)`, `(0, k)`, or `(k, k)` via fiber counts!
  refine ⟨MS, hMS_cover, ?_⟩
  have hbnd_eq : ∀ i : Fin 6,
      shoreBoundarySet e MS i =
        if Sum.inr false ∈ MH i then
          if Sum.inr true ∈ MH i then Finset.univ else {a, b}
        else
          if Sum.inr true ∈ MH i then {c, d} else ∅ := by
    intro i
    by_cases h1 : Sum.inr false ∈ MH i <;> by_cases h2 : Sum.inr true ∈ MH i <;>
      simp only [h1, h2, ↓reduceIte] <;> ext r <;>
      simp only [shoreBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and]
    · rcases hall4 r with hr | hr | hr | hr <;> subst hr
      · simp [(hMS_cut_ab i (Or.inl rfl)).mpr h1]
      · simp [(hMS_cut_ab i (Or.inr rfl)).mpr h1]
      · simp [(hMS_cut_cd i (Or.inl rfl)).mpr h2]
      · simp [(hMS_cut_cd i (Or.inr rfl)).mpr h2]
    · rcases hall4 r with hr | hr | hr | hr <;> subst hr
      · simp [(hMS_cut_ab i (Or.inl rfl)).mpr h1]
      · simp [(hMS_cut_ab i (Or.inr rfl)).mpr h1]
      · rw [hMS_cut_cd i (Or.inl rfl)]; simp [h2, hac.symm, hbc.symm]
      · rw [hMS_cut_cd i (Or.inr rfl)]; simp [h2, had.symm, hbd.symm]
    · rcases hall4 r with hr | hr | hr | hr <;> subst hr
      · rw [hMS_cut_ab i (Or.inl rfl)]; simp [h1, hac, had]
      · rw [hMS_cut_ab i (Or.inr rfl)]; simp [h1, hbc, hbd]
      · simp [(hMS_cut_cd i (Or.inl rfl)).mpr h2]
      · simp [(hMS_cut_cd i (Or.inr rfl)).mpr h2]
    · rcases hall4 r with hr | hr | hr | hr <;> subst hr
      · rw [hMS_cut_ab i (Or.inl rfl)]; simp [h1]
      · rw [hMS_cut_ab i (Or.inr rfl)]; simp [h1]
      · rw [hMS_cut_cd i (Or.inl rfl)]; simp [h2]
      · rw [hMS_cut_cd i (Or.inr rfl)]; simp [h2]
  have huniv_atom0 : (fourCutAtom 0).1 = Finset.univ ∧ (fourCutAtom 0).2 = ∅ := by
    constructor
    · decide
    · rfl
  -- Distinctness of the `4` possible boundary sets `univ`, `{a, b}`, `{c, d}`, `∅`
  have hab_ne_univ : ({a, b} : Finset (Fin 4)) ≠ Finset.univ := by
    intro h; have : c ∈ ({a, b} : Finset (Fin 4)) := by rw [h]; exact Finset.mem_univ c
    simp [hac.symm, hbc.symm] at this
  have hcd_ne_univ : ({c, d} : Finset (Fin 4)) ≠ Finset.univ := by
    intro h; have : a ∈ ({c, d} : Finset (Fin 4)) := by rw [h]; exact Finset.mem_univ a
    simp [hac, had] at this
  have hab_ne_empty : ({a, b} : Finset (Fin 4)) ≠ ∅ := Finset.insert_ne_empty a {b}
  have hcd_ne_empty : ({c, d} : Finset (Fin 4)) ≠ ∅ := Finset.insert_ne_empty c {d}
  have hab_ne_cd : ({a, b} : Finset (Fin 4)) ≠ {c, d} := by
    intro h; have : a ∈ ({c, d} : Finset (Fin 4)) := by rw [← h]; simp
    simp [hac, had] at this
  have huniv_ne_empty : (Finset.univ : Finset (Fin 4)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  -- Express `2`-coverage of `Sum.inr false` and `Sum.inr true` as sums over `Fin 6`
  have hcov_f : (∑ i : Fin 6, if Sum.inr false ∈ MH i then 1 else 0) = 2 := by
    have h := hMH_cov (Sum.inr false)
    rwa [Finset.card_filter] at h
  have hcov_t : (∑ i : Fin 6, if Sum.inr true ∈ MH i then 1 else 0) = 2 := by
    have h := hMH_cov (Sum.inr true)
    rwa [Finset.card_filter] at h
  let n11 : Nat := ∑ i : Fin 6, if Sum.inr false ∈ MH i ∧ Sum.inr true ∈ MH i then 1 else 0
  let n10 : Nat := ∑ i : Fin 6, if Sum.inr false ∈ MH i ∧ Sum.inr true ∉ MH i then 1 else 0
  let n01 : Nat := ∑ i : Fin 6, if Sum.inr false ∉ MH i ∧ Sum.inr true ∈ MH i then 1 else 0
  let n00 : Nat := ∑ i : Fin 6, if Sum.inr false ∉ MH i ∧ Sum.inr true ∉ MH i then 1 else 0
  have hsum_f : n11 + n10 = 2 := by
    rw [← hcov_f]
    dsimp [n11, n10]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hf : Sum.inr false ∈ MH i <;> by_cases ht : Sum.inr true ∈ MH i <;> simp [hf, ht]
  have hsum_t : n11 + n01 = 2 := by
    rw [← hcov_t]
    dsimp [n11, n01]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hf : Sum.inr false ∈ MH i <;> by_cases ht : Sum.inr true ∈ MH i <;> simp [hf, ht]
  have hsum_all : n11 + n10 + n01 + n00 = 6 := by
    have h6 : (∑ _i : Fin 6, (1 : Nat)) = 6 := by simp
    rw [← h6]
    dsimp [n11, n10, n01, n00]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hf : Sum.inr false ∈ MH i <;> by_cases ht : Sum.inr true ∈ MH i <;> simp [hf, ht]
  have hB_fib : ∀ X : Finset (Fin 4),
      (Finset.univ.filter (fun i : Fin 6 => shoreBoundarySet e MS i = X)).card =
        (if Finset.univ = X then n11 else 0) +
        (if ({a, b} : Finset (Fin 4)) = X then n10 else 0) +
        (if ({c, d} : Finset (Fin 4)) = X then n01 else 0) +
        (if (∅ : Finset (Fin 4)) = X then n00 else 0) := by
    intro X
    rw [Finset.card_filter]
    dsimp [n11, n10, n01, n00]
    have hrw_if : ∀ (P : Prop) [Decidable P] (f : Fin 6 → Nat),
        (if P then ∑ i : Fin 6, f i else 0) = ∑ i : Fin 6, if P then f i else 0 := by
      intro P _ f; split_ifs <;> simp
    rw [hrw_if, hrw_if, hrw_if, hrw_if]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hbnd_eq i]
    by_cases hf : Sum.inr false ∈ MH i <;> by_cases ht : Sum.inr true ∈ MH i <;> simp [hf, ht]
  have hT_fib : ∀ (x y : Fin 4) (X : Finset (Fin 4)),
      (Finset.univ.filter (fun j : Fin 6 => fourCutTypeTuple x y j = X)).card =
        (if (fourCutAtom x).1 = X then 1 else 0) +
        (if (fourCutAtom x).2 = X then 1 else 0) +
        (if (fourCutAtom y).1 = X then 1 else 0) +
        (if (fourCutAtom y).2 = X then 1 else 0) +
        (if (∅ : Finset (Fin 4)) = X then 2 else 0) := by
    intro x y X
    rw [Finset.card_filter, Fin.sum_univ_six]
    dsimp [fourCutTypeTuple]
    by_cases h1 : (fourCutAtom x).1 = X <;>
      by_cases h2 : (fourCutAtom x).2 = X <;>
      by_cases h3 : (fourCutAtom y).1 = X <;>
      by_cases h4 : (fourCutAtom y).2 = X <;>
      by_cases h5 : (∅ : Finset (Fin 4)) = X <;>
      simp [h1, h2, h3, h4, h5]
  have hn11_cases : n11 = 2 ∨ n11 = 1 ∨ n11 = 0 := by omega
  rcases hn11_cases with hn | hn | hn
  · left
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib 0 0 X, huniv_atom0.1, huniv_atom0.2]
    have h10 : n10 = 0 := by omega
    have h01 : n01 = 0 := by omega
    have h00 : n00 = 4 := by omega
    rw [hn, h10, h01, h00]
    by_cases hU : (Finset.univ : Finset (Fin 4)) = X <;>
      by_cases hE : (∅ : Finset (Fin 4)) = X <;> simp [hU, hE]
  · right; left
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib 0 k X, huniv_atom0.1, huniv_atom0.2, hatom.1, hatom.2]
    have h10 : n10 = 1 := by omega
    have h01 : n01 = 1 := by omega
    have h00 : n00 = 3 := by omega
    rw [hn, h10, h01, h00]
    by_cases hU : (Finset.univ : Finset (Fin 4)) = X <;>
      by_cases hAB : ({a, b} : Finset (Fin 4)) = X <;>
      by_cases hCD : ({c, d} : Finset (Fin 4)) = X <;>
      by_cases hE : (∅ : Finset (Fin 4)) = X <;> simp [hU, hAB, hCD, hE]
  · right; right
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib k k X, hatom.1, hatom.2]
    have h10 : n10 = 2 := by omega
    have h01 : n01 = 2 := by omega
    have h00 : n00 = 2 := by omega
    rw [hn, h10, h01, h00]
    by_cases hU : (Finset.univ : Finset (Fin 4)) = X <;>
      by_cases hAB : ({a, b} : Finset (Fin 4)) = X <;>
      by_cases hCD : ({c, d} : Finset (Fin 4)) = X <;>
      by_cases hE : (∅ : Finset (Fin 4)) = X <;> simp [hU, hAB, hCD, hE]

/-- Dumbbell-closure shore multigraph on `{v : V // v ∈ S} ⊕ Bool`, adding two synthetic
degree-`3` vertices `Sum.inr false` (joined to `u a`, `u b`) and `Sum.inr true` (joined to
`u c`, `u d`) linked by the synthetic bridge edge `Sum.inr 4`. -/
def dumbbellClosureGraph {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S}) (a b c d : Fin 4) :
    OrientedGraph ({v : V // v ∈ S} ⊕ Bool) ({f : E // f ∈ internalEdges G S} ⊕ Fin 5) where
  src
    | Sum.inl f => Sum.inl ⟨G.src f.1, (Finset.mem_filter.mp f.2).2.1⟩
    | Sum.inr t =>
        (![Sum.inl (u a), Sum.inl (u b), Sum.inl (u c), Sum.inl (u d), Sum.inr false] :
          Fin 5 → {v : V // v ∈ S} ⊕ Bool) t
  dst
    | Sum.inl f => Sum.inl ⟨G.dst f.1, (Finset.mem_filter.mp f.2).2.2⟩
    | Sum.inr t =>
        (![Sum.inr false, Sum.inr false, Sum.inr true, Sum.inr true, Sum.inr true] :
          Fin 5 → {v : V // v ∈ S} ⊕ Bool) t

lemma incidentEdges_dumbbellClosureGraph_inr_false
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S}) (a b c d : Fin 4) :
    incidentEdges (dumbbellClosureGraph G S u a b c d) (Sum.inr false) =
      {Sum.inr 0, Sum.inr 1, Sum.inr 4} := by
  ext x
  rw [incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  cases x with
  | inl f => simp [dumbbellClosureGraph]
  | inr t => fin_cases t <;> simp [dumbbellClosureGraph]

lemma incidentEdges_dumbbellClosureGraph_inr_true
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S}) (a b c d : Fin 4) :
    incidentEdges (dumbbellClosureGraph G S u a b c d) (Sum.inr true) =
      {Sum.inr 2, Sum.inr 3, Sum.inr 4} := by
  ext x
  rw [incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  cases x with
  | inl f => simp [dumbbellClosureGraph]
  | inr t => fin_cases t <;> simp [dumbbellClosureGraph]

lemma inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff
    {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u : Fin 4 → {v : V // v ∈ S})
    (a b c d : Fin 4) (t : Fin 5) (v : {v : V // v ∈ S}) :
    Sum.inr t ∈ incidentEdges (dumbbellClosureGraph G S u a b c d) (Sum.inl v) ↔
      (t = 0 ∧ u a = v) ∨ (t = 1 ∧ u b = v) ∨ (t = 2 ∧ u c = v) ∨ (t = 3 ∧ u d = v) := by
  rw [incidentEdges, Finset.mem_filter]
  fin_cases t <;> simp [dumbbellClosureGraph]

theorem dumbbellClosureGraph_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {S : Finset V} {e : Fin 4 → E}
    (hinj_e : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    {a b c d : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    IsLooplessCubic (dumbbellClosureGraph G S u a b c d) := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hall4 : ∀ r : Fin 4, r = a ∨ r = b ∨ r = c ∨ r = d := by
    intro r
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
    have hm : r ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ r
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have not_cut_of_int : ∀ {f : E}, f ∈ internalEdges G S → f ∉ cutEdges G S := by
    intro f hf
    rcases edge_trichotomy_of_cut G S f with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h
    · exact False.elim (h hf)
    · exact False.elim (h hf)
  have her_cut : ∀ r : Fin 4, e r ∈ cutEdges G S :=
    fun r => by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
  refine isLooplessCubic_of_card_incidentEdges ?_ ?_
  · rintro (f | t)
    · exact fun h => hcubic.1 f.1 (congrArg Subtype.val (Sum.inl.inj h))
    · fin_cases t <;> simp [dumbbellClosureGraph]
  · rintro (v | (_ | _))
    · have hbij : (incidentEdges (dumbbellClosureGraph G S u a b c d) (Sum.inl v)).card =
          (incidentEdges G v.1).card := by
        refine Finset.card_bij
          (fun x _ => match x with
            | Sum.inl f => f.1
            | Sum.inr t => (![e a, e b, e c, e d, e a] : Fin 5 → E) t) ?_ ?_ ?_
        · intro x hx
          cases x with
          | inl f =>
            rw [incidentEdges, Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [dumbbellClosureGraph, Sum.inl.injEq, Subtype.ext_iff] using hx.2
          | inr t =>
            rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hx
            rcases hx with ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩
            · have h := cutShoreEndpoint_mem_incidentEdges G S (e a) (her_cut a)
              rwa [← hu_def a, hvu] at h
            · have h := cutShoreEndpoint_mem_incidentEdges G S (e b) (her_cut b)
              rwa [← hu_def b, hvu] at h
            · have h := cutShoreEndpoint_mem_incidentEdges G S (e c) (her_cut c)
              rwa [← hu_def c, hvu] at h
            · have h := cutShoreEndpoint_mem_incidentEdges G S (e d) (her_cut d)
              rwa [← hu_def d, hvu] at h
        · intro x₁ hx₁ x₂ hx₂ heq
          cases x₁ with
          | inl f₁ =>
            cases x₂ with
            | inl f₂ => exact congrArg Sum.inl (Subtype.ext heq)
            | inr t₂ =>
              exfalso
              dsimp at heq
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hx₂
              rcases hx₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                exact not_cut_of_int f₁.2 (heq ▸ her_cut _)
          | inr t₁ =>
            rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hx₁
            cases x₂ with
            | inl f₂ =>
              exfalso
              dsimp at heq
              rcases hx₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                exact not_cut_of_int f₂.2 (heq.symm ▸ her_cut _)
            | inr t₂ =>
              dsimp at heq
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hx₂
              have hr : (![a, b, c, d, a] : Fin 5 → Fin 4) t₁ = (![a, b, c, d, a] : Fin 5 → Fin 4) t₂ := by
                apply hinj_e
                rcases hx₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  rcases hx₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  exact heq
              rcases hx₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                rcases hx₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                first | rfl | (exfalso; exact absurd hr (by simp [hab, hac, had, hbc, hbd, hcd,
                   Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]))
        · intro g hg
          rcases Finset.mem_union.mp (incidentEdges_subset_shoreEdges G v.2 hg) with hint | hcut
          · refine ⟨Sum.inl ⟨g, hint⟩, ?_, rfl⟩
            rw [incidentEdges, Finset.mem_filter] at hg ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [dumbbellClosureGraph, Sum.inl.injEq, Subtype.ext_iff] using hg.2
          · have he_eq := apply_fourCutIndex_of_mem_cutEdges hcut_eq hcut
            have hv_eq := eq_cutShoreEndpoint_of_mem_incidentEdges G S v hcut hg
            have hu_eq : u (fourCutIndex e g) = v := by
              rw [hu_def]; apply Subtype.ext
              have := congrArg Subtype.val hv_eq
              dsimp [cutShoreEndpoint] at this ⊢
              simpa only [he_eq] using this.symm
            rcases hall4 (fourCutIndex e g) with hr | hr | hr | hr
            · refine ⟨Sum.inr 0, ?_, by dsimp; rw [← hr, he_eq]⟩
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inl ⟨rfl, hr ▸ hu_eq⟩
            · refine ⟨Sum.inr 1, ?_, by dsimp; rw [← hr, he_eq]⟩
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inl ⟨rfl, hr ▸ hu_eq⟩)
            · refine ⟨Sum.inr 2, ?_, by dsimp; rw [← hr, he_eq]⟩
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hr ▸ hu_eq⟩))
            · refine ⟨Sum.inr 3, ?_, by dsimp; rw [← hr, he_eq]⟩
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inr (Or.inr ⟨rfl, hr ▸ hu_eq⟩))
      rw [hbij]
      exact Finset.card_eq_three.mpr (hcubic.2 v.1)
    · rw [incidentEdges_dumbbellClosureGraph_inr_false,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · rw [incidentEdges_dumbbellClosureGraph_inr_true,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

theorem dumbbellClosureGraph_isBridgeless
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    (h3ec : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → 3 ≤ (cutEdges G X).card)
    {S : Finset V} (hSc_ne : Sᶜ.Nonempty)
    {e : Fin 4 → E} (hinj_e : Function.Injective e)
    (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    {a b c d : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    IsBridgeless (dumbbellClosureGraph G S u a b c d) := by
  classical
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  let H := dumbbellClosureGraph G S u a b c d
  apply isBridgeless_of_two_le_cutEdges
  intro T hT hTc
  change 2 ≤ (cutEdges H T).card
  let W : Finset {v : V // v ∈ S} := Finset.univ.filter (fun v => Sum.inl v ∈ T)
  have hmem_W : ∀ v : {v : V // v ∈ S}, v ∈ W ↔ Sum.inl v ∈ T := by
    intro v; simp [W]
  -- Helper: `(cutEdges G (U.image Subtype.val)).card` for any `U ⊆ S` with internal-crossings vs `W`
  have cut_G_eq : ∀ (U : Finset {v : V // v ∈ S}),
      (∀ f : {f // f ∈ internalEdges G S},
        CrossesCut G (U.image Subtype.val) f.1 ↔ CrossesCut H T (Sum.inl f)) →
      (cutEdges G (U.image Subtype.val)).card =
        ((cutEdges H T).filter (fun x => ∃ f, x = Sum.inl f)).card +
          (Finset.univ.filter (fun r : Fin 4 => u r ∈ U)).card := by
    intro U hU_cross
    let UV : Finset V := U.image Subtype.val
    have hmem_UV : ∀ z : {v : V // v ∈ S}, z.1 ∈ UV ↔ z ∈ U := by
      intro z; simp only [UV, Finset.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => Subtype.ext heq ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
    have hnot_UV : ∀ {z : V}, z ∉ S → z ∉ UV := by
      intro z hz hmem
      rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩; exact hz y.2
    have hsub_sh : cutEdges G UV ⊆ internalEdges G S ∪ cutEdges G S := by
      intro f hf
      rcases edge_trichotomy_of_cut G S f with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
      · exact Finset.mem_union_left _ h1
      · exfalso
        rw [internalEdges, Finset.mem_filter] at h2
        have hs : G.src f ∉ UV := hnot_UV (Finset.mem_compl.mp h2.2.1)
        have hd : G.dst f ∉ UV := hnot_UV (Finset.mem_compl.mp h2.2.2)
        rcases (mem_cutEdges_iff G UV f).mp hf with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
      · exact Finset.mem_union_right _ h3
    have hdisj_ic : Disjoint (internalEdges G S) (cutEdges G S) := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      rcases edge_trichotomy_of_cut G S f with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
      · exact hno h2
      · exact hno h1
      · exact hno h1
    have hsplit : cutEdges G UV =
        (cutEdges G UV ∩ internalEdges G S) ∪ (cutEdges G UV ∩ cutEdges G S) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hf => ?_, fun h => h.elim And.left And.left⟩
      rcases Finset.mem_union.mp (hsub_sh hf) with h1 | h2
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h2⟩
    have hdisj_parts : Disjoint (cutEdges G UV ∩ internalEdges G S) (cutEdges G UV ∩ cutEdges G S) :=
      hdisj_ic.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hsplit, Finset.card_union_of_disjoint hdisj_parts]
    congr 1
    · refine Finset.card_bij
        (fun f hf => (Sum.inl ⟨f, (Finset.mem_inter.mp hf).2⟩ : {x // x ∈ internalEdges G S} ⊕ Fin 5))
        ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hcutU, hintS⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ⟨f, hintS⟩, rfl⟩
        rw [mem_cutEdges_iff] at hcutU ⊢
        exact (hU_cross ⟨f, hintS⟩).mp hcutU
      · intro f₁ _ f₂ _ h
        exact congrArg Subtype.val (Sum.inl.inj h)
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx with ⟨hx_cut, f, rfl⟩
        refine ⟨f.1, Finset.mem_inter.mpr ⟨?_, f.2⟩, rfl⟩
        rw [mem_cutEdges_iff] at hx_cut ⊢
        exact (hU_cross f).mpr hx_cut
    · refine Finset.card_bij (fun f _ => fourCutIndex e f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hcutU, hcutS⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have he_eq := apply_fourCutIndex_of_mem_cutEdges hcut_eq hcutS
        rw [hu_def (fourCutIndex e f)]
        have hep_eq :
            cutShoreEndpoint G S (e (fourCutIndex e f))
              (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) =
            cutShoreEndpoint G S f hcutS := by
          apply Subtype.ext; dsimp [cutShoreEndpoint]; simp only [he_eq]
        rw [hep_eq, ← hmem_UV]
        dsimp [cutShoreEndpoint]
        rcases (mem_cutEdges_iff G S f).mp hcutS with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · simp only [hsS, ↓reduceDIte]
          have hd_notU : G.dst f ∉ UV := hnot_UV hd_notS
          rcases (mem_cutEdges_iff G UV f).mp hcutU with ⟨hsU, _⟩ | ⟨_, hdU⟩
          · exact hsU
          · exact False.elim (hd_notU hdU)
        · simp only [hs_notS, ↓reduceDIte]
          have hs_notU : G.src f ∉ UV := hnot_UV hs_notS
          rcases (mem_cutEdges_iff G UV f).mp hcutU with ⟨hsU, _⟩ | ⟨_, hdU⟩
          · exact False.elim (hs_notU hsU)
          · exact hdU
      · intro f₁ hf₁ f₂ hf₂ hidx
        have h1 := apply_fourCutIndex_of_mem_cutEdges hcut_eq (Finset.mem_inter.mp hf₁).2
        have h2 := apply_fourCutIndex_of_mem_cutEdges hcut_eq (Finset.mem_inter.mp hf₂).2
        rw [← h1, ← h2, hidx]
      · intro r hr
        rw [Finset.mem_filter] at hr
        have herS : e r ∈ cutEdges G S := by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
        refine ⟨e r, Finset.mem_inter.mpr ⟨?_, herS⟩, fourCutIndex_apply hinj_e r⟩
        have hurU : (u r).1 ∈ UV := (hmem_UV (u r)).mpr hr.2
        rw [hu_def r] at hurU
        dsimp [cutShoreEndpoint] at hurU
        rw [mem_cutEdges_iff]
        rcases (mem_cutEdges_iff G S (e r)).mp herS with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
        · simp only [hsS, ↓reduceDIte] at hurU
          exact Or.inl ⟨hurU, hnot_UV hd_notS⟩
        · simp only [hs_notS, ↓reduceDIte] at hurU
          exact Or.inr ⟨hnot_UV hs_notS, hurU⟩
  -- Handle `W = ∅`, `W = univ`, and `(W.Nonempty ∧ Wᶜ.Nonempty)`
  by_cases hW_emp : W = ∅
  · have hno_inl : ∀ v : {v : V // v ∈ S}, Sum.inl v ∉ T := by
      intro v hv; have : v ∈ W := (hmem_W v).mpr hv; simp [hW_emp] at this
    rcases hT with ⟨z, hzT⟩
    cases z with
    | inl v => exact False.elim (hno_inl v hzT)
    | inr b =>
      cases b
      · have hsub : ({Sum.inr 0, Sum.inr 1} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)) ⊆ cutEdges H T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rw [mem_cutEdges_iff] <;>
            exact Or.inr ⟨hno_inl _, hzT⟩
        have h2 : ({Sum.inr 0, Sum.inr 1} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        linarith [Finset.card_le_card hsub]
      · have hsub : ({Sum.inr 2, Sum.inr 3} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)) ⊆ cutEdges H T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rw [mem_cutEdges_iff] <;>
            exact Or.inr ⟨hno_inl _, hzT⟩
        have h2 : ({Sum.inr 2, Sum.inr 3} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        linarith [Finset.card_le_card hsub]
  · by_cases hW_univ : W = Finset.univ
    · have hall_inl : ∀ v : {v : V // v ∈ S}, Sum.inl v ∈ T := by
        intro v; apply (hmem_W v).mp; simp [hW_univ]
      rcases hTc with ⟨z, hzTc⟩
      rw [Finset.mem_compl] at hzTc
      cases z with
      | inl v => exact False.elim (hzTc (hall_inl v))
      | inr b =>
        cases b
        · have hsub : ({Sum.inr 0, Sum.inr 1} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)) ⊆ cutEdges H T := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> rw [mem_cutEdges_iff] <;>
              exact Or.inl ⟨hall_inl _, hzTc⟩
          have h2 : ({Sum.inr 0, Sum.inr 1} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
          linarith [Finset.card_le_card hsub]
        · have hsub : ({Sum.inr 2, Sum.inr 3} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)) ⊆ cutEdges H T := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> rw [mem_cutEdges_iff] <;>
              exact Or.inl ⟨hall_inl _, hzTc⟩
          have h2 : ({Sum.inr 2, Sum.inr 3} : Finset ({f // f ∈ internalEdges G S} ⊕ Fin 5)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
          linarith [Finset.card_le_card hsub]
    · -- Both `W` and `Wᶜ` are nonempty!
      have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_emp
      have hWc_ne : Wᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; apply hW_univ
        rw [← compl_compl W, h, Finset.compl_empty]
      have hU_compl_ne : ∀ U : Finset {v : V // v ∈ S}, (U.image Subtype.val)ᶜ.Nonempty := by
        intro U
        rcases hSc_ne with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [Finset.mem_compl] at hx ⊢
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩; exact hx y.2
      have hW_cross : ∀ f : {f // f ∈ internalEdges G S},
          CrossesCut G (W.image Subtype.val) f.1 ↔ CrossesCut H T (Sum.inl f) := by
        intro f
        have hmem_WV : ∀ z : {v : V // v ∈ S}, z.1 ∈ W.image Subtype.val ↔ Sum.inl z ∈ T := by
          intro z; rw [← hmem_W z]; simp only [Finset.mem_image]
          exact ⟨fun ⟨y, hy, heq⟩ => Subtype.ext heq ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
        let s : {v : V // v ∈ S} := ⟨G.src f.1, (Finset.mem_filter.mp f.2).2.1⟩
        let d' : {v : V // v ∈ S} := ⟨G.dst f.1, (Finset.mem_filter.mp f.2).2.2⟩
        change ((s.1 ∈ W.image Subtype.val ∧ d'.1 ∉ W.image Subtype.val) ∨
            (s.1 ∉ W.image Subtype.val ∧ d'.1 ∈ W.image Subtype.val)) ↔
          ((Sum.inl s ∈ T ∧ Sum.inl d' ∉ T) ∨ (Sum.inl s ∉ T ∧ Sum.inl d' ∈ T))
        rw [hmem_WV s, hmem_WV d']
      have hWc_cross : ∀ f : {f // f ∈ internalEdges G S},
          CrossesCut G (Wᶜ.image Subtype.val) f.1 ↔ CrossesCut H T (Sum.inl f) := by
        intro f
        have hmem_WcV : ∀ z : {v : V // v ∈ S}, z.1 ∈ Wᶜ.image Subtype.val ↔ Sum.inl z ∉ T := by
          intro z; rw [← hmem_W z, ← Finset.mem_compl]; simp only [Finset.mem_image]
          exact ⟨fun ⟨y, hy, heq⟩ => Subtype.ext heq ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
        let s : {v : V // v ∈ S} := ⟨G.src f.1, (Finset.mem_filter.mp f.2).2.1⟩
        let d' : {v : V // v ∈ S} := ⟨G.dst f.1, (Finset.mem_filter.mp f.2).2.2⟩
        change ((s.1 ∈ Wᶜ.image Subtype.val ∧ d'.1 ∉ Wᶜ.image Subtype.val) ∨
            (s.1 ∉ Wᶜ.image Subtype.val ∧ d'.1 ∈ Wᶜ.image Subtype.val)) ↔
          ((Sum.inl s ∈ T ∧ Sum.inl d' ∉ T) ∨ (Sum.inl s ∉ T ∧ Sum.inl d' ∈ T))
        rw [hmem_WcV s, hmem_WcV d']
        by_cases hs : Sum.inl s ∈ T <;> by_cases hd : Sum.inl d' ∈ T <;> simp [hs, hd]
      have h3W : 3 ≤ (cutEdges G (W.image Subtype.val)).card :=
        h3ec _ (hW_ne.image _) (hU_compl_ne W)
      have h3Wc : 3 ≤ (cutEdges G (Wᶜ.image Subtype.val)).card :=
        h3ec _ (hWc_ne.image _) (hU_compl_ne Wᶜ)
      rw [cut_G_eq W hW_cross] at h3W
      rw [cut_G_eq Wᶜ hWc_cross] at h3Wc
      have hk_sum :
          (Finset.univ.filter (fun r : Fin 4 => u r ∈ W)).card +
            (Finset.univ.filter (fun r : Fin 4 => u r ∈ Wᶜ)).card = 4 := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h4 : (∑ _r : Fin 4, (1 : Nat)) = 4 := by simp
        conv_rhs => rw [← h4]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        by_cases h : u r ∈ W <;> simp [h]
      have hint_ge1 : 1 ≤ ((cutEdges H T).filter (fun x => ∃ f, x = Sum.inl f)).card := by omega
      have hpart : cutEdges H T =
          ((cutEdges H T).filter (fun x => ∃ f, x = Sum.inl f)) ∪
          ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hx => ?_, fun h => h.elim And.left And.left⟩
        cases x with
        | inl f => exact Or.inl ⟨hx, f, rfl⟩
        | inr t => exact Or.inr ⟨hx, t, rfl⟩
      have hdisj : Disjoint
          ((cutEdges H T).filter (fun x => ∃ f, x = Sum.inl f))
          ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨f, rfl⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨t, ht⟩
        cases ht
      have hcard_H : (cutEdges H T).card =
          ((cutEdges H T).filter (fun x => ∃ f, x = Sum.inl f)).card +
          ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_union_of_disjoint hdisj
      have hall4 : ∀ r : Fin 4, r = a ∨ r = b ∨ r = c ∨ r = d := by
        intro r
        have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]),
            Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
        have hm : r ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ r
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      by_cases hf : Sum.inr false ∈ T <;> by_cases ht : Sum.inr true ∈ T
      · -- Both `Sum.inr false ∈ T` and `Sum.inr true ∈ T`: every `r` with `u r ∈ Wᶜ` injects into synthetic crossings
        have hinj_Wc : (Finset.univ.filter (fun r : Fin 4 => u r ∈ Wᶜ)).card ≤
            ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)).card := by
          let idxMap : Fin 4 → Fin 5 := fun r =>
            if r = a then 0 else if r = b then 1 else if r = c then 2 else 3
          refine Finset.card_le_card_of_injOn (fun r => (Sum.inr (idxMap r) : {f // f ∈ internalEdges G S} ⊕ Fin 5)) ?_ ?_
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
              hmem_W] at hr
            simp only [Finset.mem_coe, Finset.mem_filter, mem_cutEdges_iff]
            refine ⟨?_, idxMap r, rfl⟩
            rcases hall4 r with h | h | h | h <;> subst h
            · simp [idxMap, CrossesCut, H, dumbbellClosureGraph, hr, hf]
            · simp [idxMap, hab.symm, CrossesCut, H, dumbbellClosureGraph, hr, hf]
            · simp [idxMap, hac.symm, hbc.symm, CrossesCut, H, dumbbellClosureGraph, hr, ht]
            · simp [idxMap, had.symm, hbd.symm, hcd.symm, CrossesCut, H, dumbbellClosureGraph, hr, ht]
          · intro r₁ _ r₂ _ heq
            have hidx : idxMap r₁ = idxMap r₂ := Sum.inr.inj heq
            rcases hall4 r₁ with h1 | h1 | h1 | h1 <;> rcases hall4 r₂ with h2 | h2 | h2 | h2 <;>
              subst h1 <;> subst h2 <;>
              simp [idxMap, hab.symm, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm] at hidx ⊢
        omega
      · -- `Sum.inr false ∈ T` and `Sum.inr true ∉ T`: `Sum.inr 4` crosses `T`!
        have h4 : (Sum.inr 4 : {f // f ∈ internalEdges G S} ⊕ Fin 5) ∈
            (cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t) := by
          rw [Finset.mem_filter, mem_cutEdges_iff]
          exact ⟨Or.inl ⟨hf, ht⟩, 4, rfl⟩
        have h1 : 1 ≤ ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)).card :=
          Finset.card_pos.mpr ⟨_, h4⟩
        omega
      · -- `Sum.inr false ∉ T` and `Sum.inr true ∈ T`: `Sum.inr 4` crosses `T`!
        have h4 : (Sum.inr 4 : {f // f ∈ internalEdges G S} ⊕ Fin 5) ∈
            (cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t) := by
          rw [Finset.mem_filter, mem_cutEdges_iff]
          exact ⟨Or.inr ⟨hf, ht⟩, 4, rfl⟩
        have h1 : 1 ≤ ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)).card :=
          Finset.card_pos.mpr ⟨_, h4⟩
        omega
      · -- Neither `Sum.inr false` nor `Sum.inr true` in `T`: every `r` with `u r ∈ W` injects into synthetic crossings
        have hinj_W : (Finset.univ.filter (fun r : Fin 4 => u r ∈ W)).card ≤
            ((cutEdges H T).filter (fun x => ∃ t : Fin 5, x = Sum.inr t)).card := by
          let idxMap : Fin 4 → Fin 5 := fun r =>
            if r = a then 0 else if r = b then 1 else if r = c then 2 else 3
          refine Finset.card_le_card_of_injOn (fun r => (Sum.inr (idxMap r) : {f // f ∈ internalEdges G S} ⊕ Fin 5)) ?_ ?_
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hmem_W] at hr
            simp only [Finset.mem_coe, Finset.mem_filter, mem_cutEdges_iff]
            refine ⟨?_, idxMap r, rfl⟩
            rcases hall4 r with h | h | h | h <;> subst h
            · simp [idxMap, CrossesCut, H, dumbbellClosureGraph, hr, hf]
            · simp [idxMap, hab.symm, CrossesCut, H, dumbbellClosureGraph, hr, hf]
            · simp [idxMap, hac.symm, hbc.symm, CrossesCut, H, dumbbellClosureGraph, hr, ht]
            · simp [idxMap, had.symm, hbd.symm, hcd.symm, CrossesCut, H, dumbbellClosureGraph, hr, ht]
          · intro r₁ _ r₂ _ heq
            have hidx : idxMap r₁ = idxMap r₂ := Sum.inr.inj heq
            rcases hall4 r₁ with h1 | h1 | h1 | h1 <;> rcases hall4 r₂ with h2 | h2 | h2 | h2 <;>
              subst h1 <;> subst h2 <;>
              simp [idxMap, hab.symm, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm] at hidx ⊢
        omega

theorem exists_shoreSixCover_of_dumbbellClosureGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {S : Finset V} {e : Fin 4 → E}
    (hinj_e : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {u : Fin 4 → {v : V // v ∈ S}}
    (hu_def : ∀ r : Fin 4, u r = cutShoreEndpoint G S (e r)
      (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)))
    {a b c d j k : Fin 4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hatom_j : (fourCutAtom j).1 = {a, c} ∧ (fourCutAtom j).2 = {b, d})
    (hatom_k : (fourCutAtom k).1 = {a, d} ∧ (fourCutAtom k).2 = {b, c})
    (hcov : HasBergeFulkersonCover (dumbbellClosureGraph G S u a b c d)) :
    ∃ MS : Fin 6 → Finset E,
      IsShoreSixCover G S MS ∧
      (ShoreHasType e MS j j ∨ ShoreHasType e MS j k ∨ ShoreHasType e MS k k) := by
  rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
  rcases hcov with ⟨MH, hMH_one, hMH_cov⟩
  let H := dumbbellClosureGraph G S u a b c d
  have her_cut : ∀ r : Fin 4, e r ∈ cutEdges G S :=
    fun r => by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
  have not_cut_of_int : ∀ {f : E}, f ∈ internalEdges G S → f ∉ cutEdges G S := by
    intro f hf
    rcases edge_trichotomy_of_cut G S f with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h
    · exact False.elim (h hf)
    · exact False.elim (h hf)
  have hall4 : ∀ r : Fin 4, r = a ∨ r = b ∨ r = c ∨ r = d := by
    intro r
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
    have hm : r ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ r
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  let intPart : Fin 6 → Finset E := fun i =>
    Finset.univ.filter (fun f : E =>
      ∃ h : f ∈ internalEdges G S,
        (Sum.inl ⟨f, h⟩ : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i)
  let MS : Fin 6 → Finset E := fun i =>
    intPart i ∪
      (if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then ({e a} : Finset E) else ∅) ∪
      (if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then ({e b} : Finset E) else ∅) ∪
      (if (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then ({e c} : Finset E) else ∅) ∪
      (if (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then ({e d} : Finset E) else ∅)
  have hMS_int_iff : ∀ (i : Fin 6) {f : E} (hf : f ∈ internalEdges G S),
      f ∈ MS i ↔ (Sum.inl ⟨f, hf⟩ : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i := by
    intro i f hf
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((((⟨_, hm⟩ | h0) | h1) | h2) | h3)
      · exact hm
      · exfalso; split_ifs at h0 with hif; · rw [Finset.mem_singleton] at h0; exact not_cut_of_int hf (h0 ▸ her_cut a)
        · exact Finset.notMem_empty f h0
      · exfalso; split_ifs at h1 with hif; · rw [Finset.mem_singleton] at h1; exact not_cut_of_int hf (h1 ▸ her_cut b)
        · exact Finset.notMem_empty f h1
      · exfalso; split_ifs at h2 with hif; · rw [Finset.mem_singleton] at h2; exact not_cut_of_int hf (h2 ▸ her_cut c)
        · exact Finset.notMem_empty f h2
      · exfalso; split_ifs at h3 with hif; · rw [Finset.mem_singleton] at h3; exact not_cut_of_int hf (h3 ▸ her_cut d)
        · exact Finset.notMem_empty f h3
    · intro hm
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hf, hm⟩)))
  have hMS_cut_a : ∀ i : Fin 6,
      e a ∈ MS i ↔ (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i := by
    intro i
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((((⟨hf, _⟩ | h0) | h1) | h2) | h3)
      · exact False.elim (not_cut_of_int hf (her_cut a))
      · split_ifs at h0 with hif; · exact hif
        · exact False.elim (Finset.notMem_empty _ h0)
      · exfalso; split_ifs at h1 with hif; · rw [Finset.mem_singleton] at h1; exact hab (hinj_e h1)
        · exact Finset.notMem_empty _ h1
      · exfalso; split_ifs at h2 with hif; · rw [Finset.mem_singleton] at h2; exact hac (hinj_e h2)
        · exact Finset.notMem_empty _ h2
      · exfalso; split_ifs at h3 with hif; · rw [Finset.mem_singleton] at h3; exact had (hinj_e h3)
        · exact Finset.notMem_empty _ h3
    · intro hm; simp [hm]
  have hMS_cut_b : ∀ i : Fin 6,
      e b ∈ MS i ↔ (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i := by
    intro i
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((((⟨hf, _⟩ | h0) | h1) | h2) | h3)
      · exact False.elim (not_cut_of_int hf (her_cut b))
      · exfalso; split_ifs at h0 with hif; · rw [Finset.mem_singleton] at h0; exact hab.symm (hinj_e h0)
        · exact Finset.notMem_empty _ h0
      · split_ifs at h1 with hif; · exact hif
        · exact False.elim (Finset.notMem_empty _ h1)
      · exfalso; split_ifs at h2 with hif; · rw [Finset.mem_singleton] at h2; exact hbc (hinj_e h2)
        · exact Finset.notMem_empty _ h2
      · exfalso; split_ifs at h3 with hif; · rw [Finset.mem_singleton] at h3; exact hbd (hinj_e h3)
        · exact Finset.notMem_empty _ h3
    · intro hm; simp [hm]
  have hMS_cut_c : ∀ i : Fin 6,
      e c ∈ MS i ↔ (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i := by
    intro i
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((((⟨hf, _⟩ | h0) | h1) | h2) | h3)
      · exact False.elim (not_cut_of_int hf (her_cut c))
      · exfalso; split_ifs at h0 with hif; · rw [Finset.mem_singleton] at h0; exact hac.symm (hinj_e h0)
        · exact Finset.notMem_empty _ h0
      · exfalso; split_ifs at h1 with hif; · rw [Finset.mem_singleton] at h1; exact hbc.symm (hinj_e h1)
        · exact Finset.notMem_empty _ h1
      · split_ifs at h2 with hif; · exact hif
        · exact False.elim (Finset.notMem_empty _ h2)
      · exfalso; split_ifs at h3 with hif; · rw [Finset.mem_singleton] at h3; exact hcd (hinj_e h3)
        · exact Finset.notMem_empty _ h3
    · intro hm; simp [hm]
  have hMS_cut_d : ∀ i : Fin 6,
      e d ∈ MS i ↔ (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i := by
    intro i
    simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((((⟨hf, _⟩ | h0) | h1) | h2) | h3)
      · exact False.elim (not_cut_of_int hf (her_cut d))
      · exfalso; split_ifs at h0 with hif; · rw [Finset.mem_singleton] at h0; exact had.symm (hinj_e h0)
        · exact Finset.notMem_empty _ h0
      · exfalso; split_ifs at h1 with hif; · rw [Finset.mem_singleton] at h1; exact hbd.symm (hinj_e h1)
        · exact Finset.notMem_empty _ h1
      · exfalso; split_ifs at h2 with hif; · rw [Finset.mem_singleton] at h2; exact hcd.symm (hinj_e h2)
        · exact Finset.notMem_empty _ h2
      · split_ifs at h3 with hif; · exact hif
        · exact False.elim (Finset.notMem_empty _ h3)
    · intro hm; simp [hm]
  have hMS_shore : IsShoreSixCover G S MS := by
    refine ⟨?_, ?_, ?_⟩
    · intro i f hf
      simp only [MS, intPart, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [shoreEdges, Finset.mem_union]
      rcases hf with ((((⟨hint, _⟩ | h0) | h1) | h2) | h3)
      · exact Or.inl hint
      · right; split_ifs at h0 with hif; · rw [Finset.mem_singleton] at h0; exact h0 ▸ her_cut a
        · exact False.elim (Finset.notMem_empty _ h0)
      · right; split_ifs at h1 with hif; · rw [Finset.mem_singleton] at h1; exact h1 ▸ her_cut b
        · exact False.elim (Finset.notMem_empty _ h1)
      · right; split_ifs at h2 with hif; · rw [Finset.mem_singleton] at h2; exact h2 ▸ her_cut c
        · exact False.elim (Finset.notMem_empty _ h2)
      · right; split_ifs at h3 with hif; · rw [Finset.mem_singleton] at h3; exact h3 ▸ her_cut d
        · exact False.elim (Finset.notMem_empty _ h3)
    · intro i v hv
      have hcard_eq : (incidentEdges G v ∩ MS i).card =
          (incidentEdges H (Sum.inl ⟨v, hv⟩) ∩ MH i).card := by
        symm
        refine Finset.card_bij
          (fun x _ => match x with
            | Sum.inl f => f.1
            | Sum.inr t => (![e a, e b, e c, e d, e a] : Fin 5 → E) t) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hinc, hm⟩
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · cases x with
            | inl f =>
              rw [incidentEdges, Finset.mem_filter] at hinc ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simpa only [H, dumbbellClosureGraph, Sum.inl.injEq, Subtype.ext_iff] using hinc.2
            | inr t =>
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hinc
              rcases hinc with ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩ | ⟨rfl, hvu⟩
              · have h := cutShoreEndpoint_mem_incidentEdges G S (e a) (her_cut a)
                rwa [← hu_def a, hvu] at h
              · have h := cutShoreEndpoint_mem_incidentEdges G S (e b) (her_cut b)
                rwa [← hu_def b, hvu] at h
              · have h := cutShoreEndpoint_mem_incidentEdges G S (e c) (her_cut c)
                rwa [← hu_def c, hvu] at h
              · have h := cutShoreEndpoint_mem_incidentEdges G S (e d) (her_cut d)
                rwa [← hu_def d, hvu] at h
          · cases x with
            | inl f => exact (hMS_int_iff i f.2).mpr hm
            | inr t =>
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hinc
              rcases hinc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact (hMS_cut_a i).mpr hm
              · exact (hMS_cut_b i).mpr hm
              · exact (hMS_cut_c i).mpr hm
              · exact (hMS_cut_d i).mpr hm
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_inter.mp hx₁ with ⟨hinc1, _⟩
          rcases Finset.mem_inter.mp hx₂ with ⟨hinc2, _⟩
          cases x₁ with
          | inl f₁ =>
            cases x₂ with
            | inl f₂ => exact congrArg Sum.inl (Subtype.ext heq)
            | inr t₂ =>
              exfalso; dsimp at heq
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hinc2
              rcases hinc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                exact not_cut_of_int f₁.2 (heq ▸ her_cut _)
          | inr t₁ =>
            rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hinc1
            cases x₂ with
            | inl f₂ =>
              exfalso; dsimp at heq
              rcases hinc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                exact not_cut_of_int f₂.2 (heq.symm ▸ her_cut _)
            | inr t₂ =>
              dsimp at heq
              rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff] at hinc2
              have hr : (![a, b, c, d, a] : Fin 5 → Fin 4) t₁ = (![a, b, c, d, a] : Fin 5 → Fin 4) t₂ := by
                apply hinj_e
                rcases hinc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  rcases hinc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  exact heq
              rcases hinc1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                rcases hinc2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                first | rfl | (exfalso; exact absurd hr (by simp [hab, hac, had, hbc, hbd, hcd,
                   Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]))
        · intro g hg
          rcases Finset.mem_inter.mp hg with ⟨hincG, hmS⟩
          rcases Finset.mem_union.mp (incidentEdges_subset_shoreEdges G hv hincG) with hint | hcut
          · refine ⟨Sum.inl ⟨g, hint⟩, Finset.mem_inter.mpr ⟨?_, (hMS_int_iff i hint).mp hmS⟩, rfl⟩
            rw [incidentEdges, Finset.mem_filter] at hincG ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [H, dumbbellClosureGraph, Sum.inl.injEq, Subtype.ext_iff] using hincG.2
          · have he_eq := apply_fourCutIndex_of_mem_cutEdges hcut_eq hcut
            have hv_eq := eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hv⟩ hcut hincG
            have hu_eq : u (fourCutIndex e g) = ⟨v, hv⟩ := by
              rw [hu_def]; apply Subtype.ext
              have := congrArg Subtype.val hv_eq
              dsimp [cutShoreEndpoint] at this ⊢; simpa only [he_eq] using this.symm
            rcases hall4 (fourCutIndex e g) with hr | hr | hr | hr
            · refine ⟨Sum.inr 0, Finset.mem_inter.mpr ⟨?_, ?_⟩, by dsimp; rw [← hr, he_eq]⟩
              · rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inl ⟨rfl, hr ▸ hu_eq⟩
              · apply (hMS_cut_a i).mp; rwa [← hr, he_eq]
            · refine ⟨Sum.inr 1, Finset.mem_inter.mpr ⟨?_, ?_⟩, by dsimp; rw [← hr, he_eq]⟩
              · rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inl ⟨rfl, hr ▸ hu_eq⟩)
              · apply (hMS_cut_b i).mp; rwa [← hr, he_eq]
            · refine ⟨Sum.inr 2, Finset.mem_inter.mpr ⟨?_, ?_⟩, by dsimp; rw [← hr, he_eq]⟩
              · rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hr ▸ hu_eq⟩))
              · apply (hMS_cut_c i).mp; rwa [← hr, he_eq]
            · refine ⟨Sum.inr 3, Finset.mem_inter.mpr ⟨?_, ?_⟩, by dsimp; rw [← hr, he_eq]⟩
              · rw [inr_mem_incidentEdges_dumbbellClosureGraph_inl_iff]; exact Or.inr (Or.inr (Or.inr ⟨rfl, hr ▸ hu_eq⟩))
              · apply (hMS_cut_d i).mp; rwa [← hr, he_eq]
      rw [hcard_eq]
      exact hMH_one i (Sum.inl ⟨v, hv⟩)
    · intro f hf
      rw [shoreEdges, Finset.mem_union] at hf
      rcases hf with hint | hcut
      · have hiff : ∀ i : Fin 6, f ∈ MS i ↔ (Sum.inl ⟨f, hint⟩ : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i :=
          fun i => hMS_int_iff i hint
        simpa only [hiff] using hMH_cov (Sum.inl ⟨f, hint⟩)
      · have he_eq := apply_fourCutIndex_of_mem_cutEdges hcut_eq hcut
        rcases hall4 (fourCutIndex e f) with hr | hr | hr | hr
        · rw [← he_eq, hr]; simpa only [hMS_cut_a] using hMH_cov (Sum.inr 0)
        · rw [← he_eq, hr]; simpa only [hMS_cut_b] using hMH_cov (Sum.inr 1)
        · rw [← he_eq, hr]; simpa only [hMS_cut_c] using hMH_cov (Sum.inr 2)
        · rw [← he_eq, hr]; simpa only [hMS_cut_d] using hMH_cov (Sum.inr 3)
  refine ⟨MS, hMS_shore, ?_⟩
  -- Degree-1 equations at `Sum.inr false` and `Sum.inr true` in each `MH i`
  have hf_sum : ∀ i : Fin 6,
      (if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) +
      (if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) +
      (if (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) = 1 := by
    intro i
    have h1 : (incidentEdges H (Sum.inr false) ∩ MH i).card = 1 := hMH_one i (Sum.inr false)
    rw [incidentEdges_dumbbellClosureGraph_inr_false] at h1
    have hflt : ({Sum.inr 0, Sum.inr 1, Sum.inr 4} ∩ MH i) =
        ({Sum.inr 0, Sum.inr 1, Sum.inr 4} : Finset ({x // x ∈ internalEdges G S} ⊕ Fin 5)).filter (· ∈ MH i) := by
      ext x; simp
    rw [hflt, Finset.card_filter,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    omega
  have ht_sum : ∀ i : Fin 6,
      (if (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) +
      (if (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) +
      (if (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) = 1 := by
    intro i
    have h1 : (incidentEdges H (Sum.inr true) ∩ MH i).card = 1 := hMH_one i (Sum.inr true)
    rw [incidentEdges_dumbbellClosureGraph_inr_true] at h1
    have hflt : ({Sum.inr 2, Sum.inr 3, Sum.inr 4} ∩ MH i) =
        ({Sum.inr 2, Sum.inr 3, Sum.inr 4} : Finset ({x // x ∈ internalEdges G S} ⊕ Fin 5)).filter (· ∈ MH i) := by
      ext x; simp
    rw [hflt, Finset.card_filter,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    omega
  have hbnd_eq : ∀ i : Fin 6,
      shoreBoundarySet e MS i =
        if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
           (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then ({a, c} : Finset (Fin 4))
        else if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
                (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then {b, d}
        else if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
                (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then {a, d}
        else if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
                (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then {b, c}
        else ∅ := by
    intro i
    have hfs := hf_sum i
    have hts := ht_sum i
    ext r
    simp only [shoreBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hr_iff : e r ∈ MS i ↔
        (r = a ∧ (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i) ∨
        (r = b ∧ (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i) ∨
        (r = c ∧ (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i) ∨
        (r = d ∧ (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i) := by
      rcases hall4 r with hr | hr | hr | hr
      · rw [hr, hMS_cut_a]; simp [hab, hac, had]
      · rw [hr, hMS_cut_b]; simp [hab.symm, hbc, hbd]
      · rw [hr, hMS_cut_c]; simp [hac.symm, hbc.symm, hcd]
      · rw [hr, hMS_cut_d]; simp [had.symm, hbd.symm, hcd.symm]
    rw [hr_iff]
    by_cases m0 : (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m1 : (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m2 : (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m3 : (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m4 : (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      simp only [m0, m1, m2, m3, m4, ↓reduceIte] at hfs hts ⊢ <;>
      first | omega | simp
  have hcov_t : ∀ t : Fin 5,
      (∑ i : Fin 6, if (Sum.inr t : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0) = 2 := by
    intro t
    have h := hMH_cov (Sum.inr t)
    rwa [Finset.card_filter] at h
  let n_ac : Nat := ∑ i : Fin 6,
    if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
       (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0
  let n_bd : Nat := ∑ i : Fin 6,
    if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
       (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0
  let n_ad : Nat := ∑ i : Fin 6,
    if (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
       (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0
  let n_bc : Nat := ∑ i : Fin 6,
    if (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i ∧
       (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0
  let n_4 : Nat := ∑ i : Fin 6,
    if (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i then 1 else 0
  have hn_4 : n_4 = 2 := hcov_t 4
  have hsum_0 : n_ac + n_ad = 2 := by
    rw [← hcov_t 0]; dsimp [n_ac, n_ad]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfs := hf_sum i; have hts := ht_sum i
    by_cases m0 : (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m1 : (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m2 : (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m3 : (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m4 : (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      simp [m0, m1, m2, m3, m4] at hfs hts ⊢
  have hsum_2 : n_ac + n_bc = 2 := by
    rw [← hcov_t 2]; dsimp [n_ac, n_bc]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfs := hf_sum i; have hts := ht_sum i
    by_cases m0 : (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m1 : (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m2 : (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m3 : (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m4 : (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      simp [m0, m1, m2, m3, m4] at hfs hts ⊢
  have hsum_3 : n_bd + n_ad = 2 := by
    rw [← hcov_t 3]; dsimp [n_bd, n_ad]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfs := hf_sum i; have hts := ht_sum i
    by_cases m0 : (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m1 : (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m2 : (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m3 : (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m4 : (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      simp [m0, m1, m2, m3, m4] at hfs hts ⊢
  have hB_fib : ∀ X : Finset (Fin 4),
      (Finset.univ.filter (fun i : Fin 6 => shoreBoundarySet e MS i = X)).card =
        (if ({a, c} : Finset (Fin 4)) = X then n_ac else 0) +
        (if ({b, d} : Finset (Fin 4)) = X then n_bd else 0) +
        (if ({a, d} : Finset (Fin 4)) = X then n_ad else 0) +
        (if ({b, c} : Finset (Fin 4)) = X then n_bc else 0) +
        (if (∅ : Finset (Fin 4)) = X then n_4 else 0) := by
    intro X
    rw [Finset.card_filter]
    dsimp [n_ac, n_bd, n_ad, n_bc, n_4]
    have hrw_if : ∀ (P : Prop) [Decidable P] (f : Fin 6 → Nat),
        (if P then ∑ i : Fin 6, f i else 0) = ∑ i : Fin 6, if P then f i else 0 := by
      intro P _ f; split_ifs <;> simp
    rw [hrw_if, hrw_if, hrw_if, hrw_if, hrw_if]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hbnd_eq i]
    have hfs := hf_sum i; have hts := ht_sum i
    by_cases m0 : (Sum.inr 0 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m1 : (Sum.inr 1 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m2 : (Sum.inr 2 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m3 : (Sum.inr 3 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      by_cases m4 : (Sum.inr 4 : {x // x ∈ internalEdges G S} ⊕ Fin 5) ∈ MH i <;>
      simp [m0, m1, m2, m3, m4] at hfs hts ⊢
  have hT_fib : ∀ (x y : Fin 4) (X : Finset (Fin 4)),
      (Finset.univ.filter (fun q : Fin 6 => fourCutTypeTuple x y q = X)).card =
        (if (fourCutAtom x).1 = X then 1 else 0) +
        (if (fourCutAtom x).2 = X then 1 else 0) +
        (if (fourCutAtom y).1 = X then 1 else 0) +
        (if (fourCutAtom y).2 = X then 1 else 0) +
        (if (∅ : Finset (Fin 4)) = X then 2 else 0) := by
    intro x y X
    rw [Finset.card_filter, Fin.sum_univ_six]
    dsimp [fourCutTypeTuple]
    by_cases h1 : (fourCutAtom x).1 = X <;>
      by_cases h2 : (fourCutAtom x).2 = X <;>
      by_cases h3 : (fourCutAtom y).1 = X <;>
      by_cases h4 : (fourCutAtom y).2 = X <;>
      by_cases h5 : (∅ : Finset (Fin 4)) = X <;>
      simp [h1, h2, h3, h4, h5]
  have hcases : n_ac = 2 ∨ n_ac = 1 ∨ n_ac = 0 := by omega
  rcases hcases with hn | hn | hn
  · left
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib j j X, hatom_j.1, hatom_j.2]
    have hbd_c : n_bd = 2 := by omega
    have had_c : n_ad = 0 := by omega
    have hbc_c : n_bc = 0 := by omega
    rw [hn, hbd_c, had_c, hbc_c, hn_4]
    by_cases h1 : ({a, c} : Finset (Fin 4)) = X <;>
      by_cases h2 : ({b, d} : Finset (Fin 4)) = X <;>
      by_cases h5 : (∅ : Finset (Fin 4)) = X <;> simp [h1, h2, h5]
  · right; left
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib j k X, hatom_j.1, hatom_j.2, hatom_k.1, hatom_k.2]
    have hbd_c : n_bd = 1 := by omega
    have had_c : n_ad = 1 := by omega
    have hbc_c : n_bc = 1 := by omega
    rw [hn, hbd_c, had_c, hbc_c, hn_4]
  · right; right
    refine exists_perm_of_fiber_card_eq _ _ (fun X => ?_)
    rw [hB_fib X, hT_fib k k X, hatom_k.1, hatom_k.2]
    have hbd_c : n_bd = 0 := by omega
    have had_c : n_ad = 2 := by omega
    have hbc_c : n_bc = 2 := by omega
    rw [hn, hbd_c, had_c, hbc_c, hn_4]
    by_cases h3 : ({a, d} : Finset (Fin 4)) = X <;>
      by_cases h4 : ({b, c} : Finset (Fin 4)) = X <;>
      by_cases h5 : (∅ : Finset (Fin 4)) = X <;> simp [h3, h4, h5]

private lemma shore_satisfies_pair_and_loop_rules
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3ec : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → 3 ≤ (cutEdges G X).card)
    (hno3 : ∀ X : Finset V, (cutEdges G X).card = 3 → X.card ≤ 1 ∨ Xᶜ.card ≤ 1)
    {A : Finset V} (hA4 : 4 ≤ A.card) (hAc4 : 4 ≤ Aᶜ.card)
    {e : Fin 4 → E} (hinj_e : Function.Injective e)
    (hcut_A : cutEdges G A = Finset.univ.image e)
    (ih : ∀ {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : OrientedGraph V' E'),
      Fintype.card V' < Fintype.card V →
      IsLooplessCubic H → IsBridgeless H → HasBergeFulkersonCover H) :
    let R : Fin 4 → Fin 4 → Prop :=
      fun x y => ∃ M : Fin 6 → Finset E, IsShoreSixCover G A M ∧ ShoreHasType e M x y
    (∀ x y, R x y → R y x) ∧
    (∀ x y, x ≠ y → R x x ∨ R x y ∨ R y y) ∧
    (∀ x, R x x → ∃ y ≠ x, ∃ z ≠ x, R x y ∧ R x z ∧ R y z) := by
  let R : Fin 4 → Fin 4 → Prop :=
    fun x y => ∃ M : Fin 6 → Finset E, IsShoreSixCover G A M ∧ ShoreHasType e M x y
  have hsym : ∀ x y, R x y → R y x := by
    rintro x y ⟨M, hM, ht⟩
    exact ⟨M, hM, shoreHasType_symm ht⟩
  have hloop : ∀ x, R x x → ∃ y ≠ x, ∃ z ≠ x, R x y ∧ R x z ∧ R y z := by
    rintro x ⟨M, hM, ht⟩
    exact loop_double_kempe_of_shoreHasType hcubic.1 hinj_e hcut_A hM ht
  let u : Fin 4 → {v : V // v ∈ A} :=
    fun r => cutShoreEndpoint G A (e r)
      (by rw [hcut_A]; exact Finset.mem_image_of_mem e (Finset.mem_univ r))
  have hinj_u : Function.Injective u :=
    fourCutEndpoints_injective hcubic h3ec hno3 hA4 hAc4 hinj_e hcut_A
  have hsum_V : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
  have hcard_pair : Fintype.card {v : V // v ∈ A} < Fintype.card V := by
    rw [Fintype.card_coe]; omega
  have hcard_dumb : Fintype.card ({v : V // v ∈ A} ⊕ Bool) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]; omega
  have hAc_ne : Aᶜ.Nonempty := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
  have hpair_rule : ∀ (a b c d k : Fin 4),
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      ((fourCutAtom k).1 = {a, b} ∧ (fourCutAtom k).2 = {c, d}) →
      R 0 0 ∨ R 0 k ∨ R k k := by
    intro a b c d k hdist hatom
    have hcov := ih (pairClosureGraph G A u a b c d) hcard_pair
      (pairClosureGraph_isLooplessCubic hcubic hinj_e hcut_A (fun _ => rfl) hinj_u hdist)
      (pairClosureGraph_isBridgeless h3ec hno3 hAc4 hinj_e hcut_A (fun _ => rfl) hinj_u hdist)
    rcases exists_shoreSixCover_of_pairClosureGraph hinj_e hcut_A (fun _ => rfl) hinj_u
      hdist hatom hcov with ⟨M, hM, h1 | h2 | h3⟩
    · exact Or.inl ⟨M, hM, h1⟩
    · exact Or.inr (Or.inl ⟨M, hM, h2⟩)
    · exact Or.inr (Or.inr ⟨M, hM, h3⟩)
  have hdumb_rule : ∀ (a b c d j k : Fin 4),
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      ((fourCutAtom j).1 = {a, c} ∧ (fourCutAtom j).2 = {b, d}) →
      ((fourCutAtom k).1 = {a, d} ∧ (fourCutAtom k).2 = {b, c}) →
      R j j ∨ R j k ∨ R k k := by
    intro a b c d j k hdist hatom_j hatom_k
    have hcov := ih (dumbbellClosureGraph G A u a b c d) hcard_dumb
      (dumbbellClosureGraph_isLooplessCubic hcubic hinj_e hcut_A (fun _ => rfl) hdist)
      (dumbbellClosureGraph_isBridgeless h3ec hAc_ne hinj_e hcut_A (fun _ => rfl) hdist)
    rcases exists_shoreSixCover_of_dumbbellClosureGraph hinj_e hcut_A (fun _ => rfl)
      hdist hatom_j hatom_k hcov with ⟨M, hM, h1 | h2 | h3⟩
    · exact Or.inl ⟨M, hM, h1⟩
    · exact Or.inr (Or.inl ⟨M, hM, h2⟩)
    · exact Or.inr (Or.inr ⟨M, hM, h3⟩)
  have h01 : R 0 0 ∨ R 0 1 ∨ R 1 1 := hpair_rule 0 1 2 3 1 (by decide) (by decide)
  have h02 : R 0 0 ∨ R 0 2 ∨ R 2 2 := hpair_rule 0 2 1 3 2 (by decide) (by decide)
  have h03 : R 0 0 ∨ R 0 3 ∨ R 3 3 := hpair_rule 0 3 1 2 3 (by decide) (by decide)
  have h12 : R 1 1 ∨ R 1 2 ∨ R 2 2 := hdumb_rule 0 3 1 2 1 2 (by decide) (by decide) (by decide)
  have h13 : R 1 1 ∨ R 1 3 ∨ R 3 3 := hdumb_rule 0 2 1 3 1 3 (by decide) (by decide) (by decide)
  have h23 : R 2 2 ∨ R 2 3 ∨ R 3 3 := hdumb_rule 0 1 2 3 2 3 (by decide) (by decide) (by decide)
  have flip : ∀ {x y : Fin 4}, R x x ∨ R x y ∨ R y y → R y y ∨ R y x ∨ R x x := by
    rintro x y (h1 | h2 | h3)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl (hsym x y h2))
    · exact Or.inl h3
  refine ⟨hsym, ?_, hloop⟩
  intro x y hne
  fin_cases x <;> fin_cases y
  · exact False.elim (hne rfl)
  · exact h01
  · exact h02
  · exact h03
  · exact flip h01
  · exact False.elim (hne rfl)
  · exact h12
  · exact h13
  · exact flip h02
  · exact flip h12
  · exact False.elim (hne rfl)
  · exact h23
  · exact flip h03
  · exact flip h13
  · exact flip h23
  · exact False.elim (hne rfl)

/-- **Máčajová–Mazzuoccolo Non-Trivial `4`-Edge-Cut Reduction (`|S| ≥ 4, |Sᶜ| ≥ 4`)**:
In a `3`-edge-connected loopless cubic multigraph `G` with no non-trivial `3`-edge-cuts, if `S`
defines a `4`-edge-cut with `4 ≤ S.card` and `4 ≤ Sᶜ.card`, and every strictly smaller bridgeless
loopless cubic multigraph admits a Berge–Fulkerson `6`-cover, then `G` admits a Berge–Fulkerson
`6`-cover. -/
theorem hasBergeFulkersonCover_of_fourEdgeCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3ec : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → 3 ≤ (cutEdges G X).card)
    (hno3 : ∀ X : Finset V, (cutEdges G X).card = 3 → X.card ≤ 1 ∨ Xᶜ.card ≤ 1)
    {S : Finset V} (hcut4 : (cutEdges G S).card = 4)
    (hS4 : 4 ≤ S.card) (hSc4 : 4 ≤ Sᶜ.card)
    (ih : ∀ {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : OrientedGraph V' E'),
      Fintype.card V' < Fintype.card V →
      IsLooplessCubic H → IsBridgeless H → HasBergeFulkersonCover H) :
    HasBergeFulkersonCover G := by
  let eqv : {f : E // f ∈ cutEdges G S} ≃ Fin 4 := (cutEdges G S).equivFinOfCardEq hcut4
  let e : Fin 4 → E := fun r => (eqv.symm r).1
  have hinj_e : Function.Injective e := by
    intro r₁ r₂ heq
    exact eqv.symm.injective (Subtype.ext heq)
  have hcut_eq : cutEdges G S = Finset.univ.image e := by
    ext f
    simp only [e, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hf => ⟨eqv ⟨f, hf⟩, by simp⟩, ?_⟩
    rintro ⟨r, rfl⟩
    exact (eqv.symm r).2
  have hcut_compl : cutEdges G Sᶜ = Finset.univ.image e := by
    rw [cutEdges_compl_eq, hcut_eq]
  have hScc4 : 4 ≤ Sᶜᶜ.card := by rwa [compl_compl]
  obtain ⟨hsym₁, hpair₁, hloop₁⟩ :=
    shore_satisfies_pair_and_loop_rules hcubic h3ec hno3 hS4 hSc4 hinj_e hcut_eq ih
  obtain ⟨hsym₂, hpair₂, hloop₂⟩ :=
    shore_satisfies_pair_and_loop_rules hcubic h3ec hno3 hSc4 hScc4 hinj_e hcut_compl ih
  obtain ⟨x, y, ⟨MS, hMS, htS⟩, ⟨MSc, hMSc, htSc⟩⟩ :=
    exists_common_type_of_pair_and_loop_rules hsym₁ hsym₂ hpair₁ hpair₂ hloop₁ hloop₂
  exact hasBergeFulkersonCover_of_common_shoreHasType hcut_eq hMS hMSc htS htSc

end TruthMines.BergeFulkersonConjecture
