import TruthMines.BergeFulkersonConjecture.FourCutReduction

/-!
# Strong-Induction Reduction of the Berge–Fulkerson Conjecture to Cyclically 5-Edge-Connected Girth-≥5 Snarks

Combines the `0`-, `2`-, `3`-, and `4`-edge-cut reductions (`CutReductions.lean`,
`FourCutKempe.lean`, `FourCutReduction.lean`) with the small-order base cases (`|V| ∈ {0, 2, 4, 6}`)
and the Moore girth-`5` lower bound (`|V| ≥ 10`) to prove the unconditional strong-induction
reduction theorem `hasBergeFulkersonCover_of_snark_case`: if every connected simple cyclically
`5`-edge-connected girth-`≥ 5` non-`3`-edge-colorable cubic graph (`IsReducedGirthFiveSnark`) of
order `|V| ≥ 10` admits a Berge–Fulkerson `6`-cover, then **every** finite bridgeless loopless cubic
multigraph `G` admits a Berge–Fulkerson `6`-cover.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### Global Vertex-Edge Parity and Bridgeless Cut Lower Bound -/

theorem three_mul_card_vert_eq_two_mul_card_edge
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    3 * Fintype.card V = 2 * Fintype.card E := by
  have h := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic Finset.univ
  have hint : internalEdges G Finset.univ = Finset.univ := by
    ext e; simp [internalEdges]
  have hcut : cutEdges G Finset.univ = ∅ := by
    ext e; simp [mem_cutEdges_iff, CrossesCut]
  rw [hint, hcut, Finset.card_empty, add_zero, Finset.card_univ, Finset.card_univ] at h
  exact h

lemma even_card_vert_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) :
    Fintype.card V % 2 = 0 := by
  have h := three_mul_card_vert_eq_two_mul_card_edge hcubic
  omega

lemma two_le_cutEdges_of_nonempty_of_isBridgeless
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) {S : Finset V}
    (hne : (cutEdges G S).Nonempty) :
    2 ≤ (cutEdges G S).card := by
  rcases hne with ⟨e₀, he₀⟩
  obtain ⟨e₁, hne10, hcr1⟩ := hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀)
  have he₁ : e₁ ∈ cutEdges G S := (mem_cutEdges_iff G S e₁).mpr hcr1
  have hsub : ({e₀, e₁} : Finset E) ⊆ cutEdges G S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc2 : ({e₀, e₁} : Finset E).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne10.symm]), Finset.card_singleton]
  linarith [Finset.card_le_card hsub]

/-! ### Base Case `|V| = 2` (`θ₃` Triple Bond) -/

theorem hasBergeFulkersonCover_of_card_eq_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hcard2 : Fintype.card V = 2) :
    HasBergeFulkersonCover G := by
  obtain ⟨u, w, huw, huniv_V⟩ := Finset.card_eq_two.mp
    (by simpa only [Finset.card_univ] using hcard2 : (Finset.univ : Finset V).card = 2)
  have hv_cases : ∀ v : V, v = u ∨ v = w := by
    intro v
    have hm : v ∈ ({u, w} : Finset V) := by rw [← huniv_V]; exact Finset.mem_univ v
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hinc_all : ∀ v : V, incidentEdges G v = Finset.univ := by
    intro v
    ext e
    rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true]
    have hne := hcubic.1 e
    rcases hv_cases v with rfl | rfl <;>
      rcases hv_cases (G.src e) with hs | hs <;>
      rcases hv_cases (G.dst e) with hd | hd
    · exact False.elim (hne (hs.trans hd.symm))
    · exact Or.inr hs
    · exact Or.inl hd
    · exact False.elim (hne (hs.trans hd.symm))
    · exact False.elim (hne (hs.trans hd.symm))
    · exact Or.inl hd
    · exact Or.inr hs
    · exact False.elim (hne (hs.trans hd.symm))
  have hcardE : Fintype.card E = 3 := by
    have h := three_mul_card_vert_eq_two_mul_card_edge hcubic
    omega
  let eqv : E ≃ Fin 3 := Fintype.equivOfCardEq (by rw [hcardE, Fintype.card_fin])
  let idx6 : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  let M : Fin 6 → Finset E := fun i => {eqv.symm (idx6 i)}
  refine ⟨M, ?_, ?_⟩
  · intro i v
    rw [hinc_all v, Finset.univ_inter]
    exact Finset.card_singleton _
  · intro e
    have hiff : ∀ i : Fin 6, e ∈ M i ↔ idx6 i = eqv e := by
      intro i
      simp only [M, Finset.mem_singleton]
      exact ⟨fun h => by rw [h, eqv.apply_symm_apply],
             fun h => by rw [h, eqv.symm_apply_apply]⟩
    simp only [hiff, idx6]
    generalize eqv e = k
    fin_cases k <;> decide

/-! ### Simplicity from `3`-Edge-Connectivity (`|V| ≥ 4`) and Base Case `|V| = 4` (`K₄`) -/

theorem isSimpleOrientedGraph_of_threeEdgeConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hcard4 : 4 ≤ Fintype.card V)
    (h3ec : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges G S).card) :
    IsSimpleOrientedGraph G := by
  refine ⟨hcubic.1, fun e₁ e₂ hsym => ?_⟩
  by_contra hne
  let S : Finset V := {G.src e₁, G.dst e₁}
  have hS_card : S.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hcubic.1 e₁]), Finset.card_singleton]
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
  have h3 := h3ec S hS_ne hSc_ne
  have he1_int : e₁ ∈ internalEdges G S := by
    simp [internalEdges, S]
  have he2_int : e₂ ∈ internalEdges G S := by
    rw [internalEdges, Finset.mem_filter]
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [S, ← h1, ← h2]
    · simp [S, ← h1, ← h2]
  have hsub : ({e₁, e₂} : Finset E) ⊆ internalEdges G S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hint_ge2 : 2 ≤ (internalEdges G S).card := by
    have hc2 : ({e₁, e₂} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  omega

theorem hasBergeFulkersonCover_of_card_eq_four
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hsimple : IsSimpleOrientedGraph G)
    (hcard4 : Fintype.card V = 4) :
    HasBergeFulkersonCover G := by
  have hcardE : Fintype.card E = 6 := by
    have h := three_mul_card_vert_eq_two_mul_card_edge hcubic
    omega
  -- Every edge `e` has `internalEdges G {G.src e, G.dst e} = {e}` and a unique complementary edge `e'`
  have hint_pair_eq : ∀ e : E, internalEdges G ({G.src e, G.dst e} : Finset V) = {e} := by
    intro e
    ext f
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsf, hdf⟩
      apply hsimple.2
      rcases hsf with h1 | h1 <;> rcases hdf with h2 | h2
      · exact False.elim (hcubic.1 f (h1.trans h2.symm))
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact False.elim (hcubic.1 f (h1.trans h2.symm))
    · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hcompl_edge : ∀ e : E,
      ∃ e' : E, internalEdges G ({G.src e, G.dst e} : Finset V)ᶜ = {e'} ∧
        ({G.src e', G.dst e'} : Finset V) = ({G.src e, G.dst e} : Finset V)ᶜ := by
    intro e
    let S : Finset V := {G.src e, G.dst e}
    have hS_card : S.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hcubic.1 e]), Finset.card_singleton]
    have hSc_card : Sᶜ.card = 2 := by
      have := Finset.card_add_card_compl S; omega
    have hparS := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
    rw [hint_pair_eq e, Finset.card_singleton] at hparS
    have hcut4 : (cutEdges G S).card = 4 := by omega
    have hparSc := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic Sᶜ
    rw [cutEdges_compl_eq, hcut4] at hparSc
    have hintSc1 : (internalEdges G Sᶜ).card = 1 := by omega
    obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hintSc1
    refine ⟨e', he'_eq, ?_⟩
    have he'_mem : e' ∈ internalEdges G Sᶜ := by rw [he'_eq]; exact Finset.mem_singleton_self e'
    rw [internalEdges, Finset.mem_filter] at he'_mem
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he'_mem.2.1
      · exact he'_mem.2.2
    · have hc2 : ({G.src e', G.dst e'} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hcubic.1 e']), Finset.card_singleton]
      change Sᶜ.card ≤ ({G.src e', G.dst e'} : Finset V).card
      omega
  let eqv : E ≃ Fin 6 := Fintype.equivOfCardEq (by rw [hcardE, Fintype.card_fin])
  let M : Fin 6 → Finset E := fun i =>
    let e := eqv.symm i
    {e} ∪ internalEdges G ({G.src e, G.dst e} : Finset V)ᶜ
  refine ⟨M, ?_, ?_⟩
  · intro i v
    let e := eqv.symm i
    obtain ⟨e', he'_eq, hends_eq⟩ := hcompl_edge e
    have hMi : M i = {e, e'} := by
      change {e} ∪ internalEdges G ({G.src e, G.dst e} : Finset V)ᶜ = {e, e'}
      rw [he'_eq]; ext x; simp
    rw [hMi]
    by_cases hv : v ∈ ({G.src e, G.dst e} : Finset V)
    · have hsingle : incidentEdges G v ∩ {e, e'} = {e} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hinc, rfl | rfl⟩
          · rfl
          · exfalso
            rw [incidentEdges, Finset.mem_filter] at hinc
            have hmem_compl : v ∈ ({G.src e, G.dst e} : Finset V)ᶜ := by
              rw [← hends_eq]
              rcases hinc.2 with rfl | rfl <;> simp
            exact (Finset.mem_compl.mp hmem_compl) hv
        · rintro rfl
          refine ⟨?_, Or.inl rfl⟩
          rw [incidentEdges, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      rw [hsingle, Finset.card_singleton]
    · have hv' : v ∈ ({G.src e', G.dst e'} : Finset V) := by
        rw [hends_eq]; exact Finset.mem_compl.mpr hv
      have hsingle : incidentEdges G v ∩ {e, e'} = {e'} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hinc, rfl | rfl⟩
          · exfalso
            rw [incidentEdges, Finset.mem_filter] at hinc
            apply hv
            rcases hinc.2 with rfl | rfl <;> simp
          · rfl
        · rintro rfl
          refine ⟨?_, Or.inr rfl⟩
          rw [incidentEdges, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
      rw [hsingle, Finset.card_singleton]
  · intro f
    obtain ⟨f', hf'_eq, hf'_ends⟩ := hcompl_edge f
    have hff'_ne : f ≠ f' := by
      intro heq
      have hmem : G.src f ∈ ({G.src f, G.dst f} : Finset V)ᶜ := by
        rw [← hf'_ends, ← heq]; simp
      exact (Finset.mem_compl.mp hmem) (by simp)
    have hsym_compl : ∀ e : E,
        f ∈ internalEdges G ({G.src e, G.dst e} : Finset V)ᶜ ↔
          e ∈ internalEdges G ({G.src f, G.dst f} : Finset V)ᶜ := by
      intro e
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨fun h => h1 h.symm, fun h => h3 h.symm⟩,
               ⟨fun h => h2 h.symm, fun h => h4 h.symm⟩⟩
    have hflt_eq : (Finset.univ.filter (fun i : Fin 6 => f ∈ M i)) = {eqv f, eqv f'} := by
      ext i
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_insert, hsym_compl, hf'_eq]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl (by rw [h1, eqv.apply_symm_apply])
        · exact Or.inr (by rw [← h2, eqv.apply_symm_apply])
      · rintro (h1 | h2)
        · exact Or.inl (by rw [h1, eqv.symm_apply_apply])
        · exact Or.inr (by rw [h2, eqv.symm_apply_apply])
    rw [hflt_eq, Finset.card_insert_of_notMem (by simp [eqv.injective.ne hff'_ne]),
      Finset.card_singleton]

/-! ### Triangle-Freeness (`|V| ≥ 6`) and Base Case `|V| = 6` (`K₃,₃`) -/

theorem isTriangleFree_of_no_nontrivial_threeCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hcard6 : 6 ≤ Fintype.card V)
    (h3ec : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges G S).card)
    (hno3 : ∀ S : Finset V, (cutEdges G S).card = 3 → S.card ≤ 1 ∨ Sᶜ.card ≤ 1) :
    IsTriangleFreeOrientedGraph G := by
  rintro x y z hxy hyz hxz ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩⟩
  let S : Finset V := {x, y, z}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hSc_card : 3 ≤ Sᶜ.card := by
    have := Finset.card_add_card_compl S; omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
  have h3 := h3ec S hS_ne hSc_ne
  have mem_int_of_sym : ∀ {e : E} {a b : V}, a ∈ S → b ∈ S →
      s(G.src e, G.dst e) = s(a, b) → e ∈ internalEdges G S := by
    intro e a b ha hb hsym
    rw [internalEdges, Finset.mem_filter]
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Finset.mem_univ _, h1 ▸ ha, h2 ▸ hb⟩
    · exact ⟨Finset.mem_univ _, h1 ▸ hb, h2 ▸ ha⟩
  have he1_int : e₁ ∈ internalEdges G S := mem_int_of_sym (by simp [S]) (by simp [S]) he₁
  have he2_int : e₂ ∈ internalEdges G S := mem_int_of_sym (by simp [S]) (by simp [S]) he₂
  have he3_int : e₃ ∈ internalEdges G S := mem_int_of_sym (by simp [S]) (by simp [S]) he₃
  have he12 : e₁ ≠ e₂ := by
    intro h; rw [h, he₂] at he₁
    rcases Sym2.eq_iff.mp he₁.symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hxz h1
  have he13 : e₁ ≠ e₃ := by
    intro h; rw [h, he₃] at he₁
    rcases Sym2.eq_iff.mp he₁.symm with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hyz h2
    · exact hxz h1
  have he23 : e₂ ≠ e₃ := by
    intro h; rw [h, he₃] at he₂
    rcases Sym2.eq_iff.mp he₂.symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy.symm h1
    · exact hyz h1
  have hsub : ({e₁, e₂, e₃} : Finset E) ⊆ internalEdges G S := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> assumption
  have hint_ge3 : 3 ≤ (internalEdges G S).card := by
    have hc3 : ({e₁, e₂, e₃} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [he12, he13]),
        Finset.card_insert_of_notMem (by simp [he23]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  have hcut3 : (cutEdges G S).card = 3 := by omega
  rcases hno3 S hcut3 with hle | hle <;> omega

theorem hasBergeFulkersonCover_of_card_eq_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hsimple : IsSimpleOrientedGraph G) (htri : IsTriangleFreeOrientedGraph G)
    (hcard6 : Fintype.card V = 6) :
    HasBergeFulkersonCover G := by
  have hcardE : Fintype.card E = 9 := by
    have h := three_mul_card_vert_eq_two_mul_card_edge hcubic
    omega
  let other : V → E → V := fun v e => if G.src e = v then G.dst e else G.src e
  have hother_sym : ∀ {v : V} {e : E}, e ∈ incidentEdges G v →
      s(G.src e, G.dst e) = s(v, other v e) := by
    intro v e he
    rw [incidentEdges, Finset.mem_filter] at he
    dsimp [other]
    rcases he.2 with hdst | hsrc
    · have hne : G.src e ≠ v := fun hs => hcubic.1 e (hs.trans hdst.symm)
      simp only [hne, ↓reduceIte, hdst, Sym2.eq_swap]
    · simp only [hsrc, ↓reduceIte]
  have hother_ne : ∀ {v : V} {e : E}, e ∈ incidentEdges G v → other v e ≠ v := by
    intro v e he heq
    have h := hother_sym he
    rw [heq] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hcubic.1 e (h1.trans h2.symm)
  have hother_injOn : ∀ v : V, Set.InjOn (other v) (incidentEdges G v : Set E) := by
    intro v e₁ he₁ e₂ he₂ heq
    apply hsimple.2
    rw [hother_sym he₁, hother_sym he₂, heq]
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let B : Finset V := (incidentEdges G v₀).image (other v₀)
  have hB_card : B.card = 3 := by
    rw [Finset.card_image_of_injOn (hother_injOn v₀)]
    exact Finset.card_eq_three.mpr (hcubic.2 v₀)
  -- `B` has zero internal edges because `G` is triangle-free!
  have hintB_emp : internalEdges G B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [internalEdges, Finset.mem_filter] at hf
    rcases Finset.mem_image.mp hf.2.1 with ⟨e₁, he₁, heq₁⟩
    rcases Finset.mem_image.mp hf.2.2 with ⟨e₂, he₂, heq₂⟩
    have hne_sd : G.src f ≠ G.dst f := hcubic.1 f
    have hv₀_ns : v₀ ≠ G.src f := by rw [← heq₁]; exact (hother_ne he₁).symm
    have hv₀_nd : v₀ ≠ G.dst f := by rw [← heq₂]; exact (hother_ne he₂).symm
    exact htri v₀ (G.src f) (G.dst f) hv₀_ns hne_sd hv₀_nd
      ⟨⟨e₁, by rw [hother_sym he₁, heq₁]⟩, ⟨f, rfl⟩, ⟨e₂, by rw [hother_sym he₂, heq₂]⟩⟩
  have hcutB_card : (cutEdges G B).card = 9 := by
    have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic B
    rw [hintB_emp, Finset.card_empty] at hpar
    omega
  have hcutB_univ : cutEdges G B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcutB_card, hcardE]
  let A : Finset V := Bᶜ
  have hA_card : A.card = 3 := by
    dsimp [A]; have := Finset.card_add_card_compl B; omega
  -- Every `a ∈ A` and `b ∈ B` are joined by an edge of `G`!
  have hex_edge_AB : ∀ {a b : V}, a ∈ A → b ∈ B →
      ∃ e : E, s(G.src e, G.dst e) = s(a, b) := by
    intro a b ha hb
    have himg_sub : (incidentEdges G a).image (other a) ⊆ B := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
      have he_cut : e ∈ cutEdges G B := by rw [hcutB_univ]; exact Finset.mem_univ e
      have ha_notB : a ∉ B := Finset.mem_compl.mp ha
      rw [incidentEdges, Finset.mem_filter] at he
      dsimp [other]
      rcases (mem_cutEdges_iff G B e).mp he_cut with ⟨hsB, hd_notB⟩ | ⟨hs_notB, hdB⟩
      · have hne : G.src e ≠ a := fun h => ha_notB (h ▸ hsB)
        simp only [hne, ↓reduceIte]; exact hsB
      · rcases he.2 with hdst | hsrc
        · exact False.elim (ha_notB (hdst ▸ hdB))
        · simp only [hsrc, ↓reduceIte]; exact hdB
    have himg_card : ((incidentEdges G a).image (other a)).card = 3 := by
      rw [Finset.card_image_of_injOn (hother_injOn a)]
      exact Finset.card_eq_three.mpr (hcubic.2 a)
    have himg_eq : (incidentEdges G a).image (other a) = B :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    rw [← himg_eq, Finset.mem_image] at hb
    rcases hb with ⟨e, he, rfl⟩
    exact ⟨e, hother_sym he⟩
  let eqA : {v : V // v ∈ A} ≃ Fin 3 := A.equivFinOfCardEq hA_card
  let eqB : {v : V // v ∈ B} ≃ Fin 3 := B.equivFinOfCardEq hB_card
  let matchOfPerm : Equiv.Perm (Fin 3) → Finset E := fun σ =>
    Finset.univ.filter (fun e : E =>
      ∃ i : Fin 3, s(G.src e, G.dst e) = s((eqA.symm i).1, (eqB.symm (σ i)).1))
  have hmatch_oneFactor : ∀ σ : Equiv.Perm (Fin 3), IsOneFactor G (matchOfPerm σ) := by
    intro σ v
    by_cases hvA : v ∈ A
    · let i := eqA ⟨v, hvA⟩
      have hai : (eqA.symm i).1 = v := by simp [i]
      obtain ⟨e₀, he₀⟩ := hex_edge_AB hvA (eqB.symm (σ i)).2
      have hsingle : incidentEdges G v ∩ matchOfPerm σ = {e₀} := by
        ext e
        simp only [matchOfPerm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hinc, j, hj⟩
          have hv_mem : v ∈ s((eqA.symm j).1, (eqB.symm (σ j)).1) := by
            rw [← hj]
            rw [incidentEdges, Finset.mem_filter] at hinc
            rcases hinc.2 with rfl | rfl
            · exact Sym2.mem_mk_right _ _
            · exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hv_mem with hva | hvb
          · have hji : j = i := by
              have hsub_eq : eqA.symm j = ⟨v, hvA⟩ := Subtype.ext hva.symm
              simpa [i] using congrArg eqA hsub_eq
            subst hji
            apply hsimple.2
            rw [hj, he₀, hai]
          · exfalso
            exact (Finset.mem_compl.mp hvA) (hvb ▸ (eqB.symm (σ j)).2)
        · rintro rfl
          refine ⟨?_, i, by rwa [hai]⟩
          rw [incidentEdges, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Sym2.eq_iff.mp he₀ with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inr h1
          · exact Or.inl h2
      rw [hsingle, Finset.card_singleton]
    · have hvB : v ∈ B := by
        by_contra hnotB; exact hvA (Finset.mem_compl.mpr hnotB)
      let k := eqB ⟨v, hvB⟩
      let i := σ.symm k
      have hbi : (eqB.symm (σ i)).1 = v := by simp [i, k]
      obtain ⟨e₀, he₀⟩ := hex_edge_AB (eqA.symm i).2 hvB
      have hsingle : incidentEdges G v ∩ matchOfPerm σ = {e₀} := by
        ext e
        simp only [matchOfPerm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hinc, j, hj⟩
          have hv_mem : v ∈ s((eqA.symm j).1, (eqB.symm (σ j)).1) := by
            rw [← hj]
            rw [incidentEdges, Finset.mem_filter] at hinc
            rcases hinc.2 with rfl | rfl
            · exact Sym2.mem_mk_right _ _
            · exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hv_mem with hva | hvb
          · exfalso
            exact (Finset.mem_compl.mp (eqA.symm j).2) (hva ▸ hvB)
          · have hji : j = i := by
              have hsub_eq : eqB.symm (σ j) = ⟨v, hvB⟩ := Subtype.ext hvb.symm
              have hσj : σ j = k := by simpa [k] using congrArg eqB hsub_eq
              simpa [i] using congrArg σ.symm hσj
            subst hji
            apply hsimple.2
            rw [hj, he₀, hbi]
        · rintro rfl
          refine ⟨?_, i, by rwa [hbi]⟩
          rw [incidentEdges, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Sym2.eq_iff.mp he₀ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h2
          · exact Or.inr h1
      rw [hsingle, Finset.card_singleton]
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  have hdisj : matchOfPerm σ₀ ∩ matchOfPerm σ₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [matchOfPerm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [hi] at hj
    rcases Sym2.eq_iff.mp hj with ⟨_, hB_eq⟩ | ⟨hAB_eq, _⟩
    · have hb_sub : eqB.symm (σ₀ i) = eqB.symm (σ₁ j) := Subtype.ext hB_eq
      have hA_eq : (eqA.symm i).1 = (eqA.symm j).1 := (Sym2.eq_iff.mp hj).resolve_right
        (fun h => (Finset.mem_compl.mp (eqA.symm i).2) (h.1 ▸ (eqB.symm (σ₁ j)).2)) |>.1
      have hij : i = j := eqA.symm.injective (Subtype.ext hA_eq)
      subst hij
      have h01 : σ₀ i = σ₁ i := eqB.symm.injective hb_sub
      change i = i + 1 at h01
      exact absurd h01 (by fin_cases i <;> decide)
    · exact (Finset.mem_compl.mp (eqA.symm i).2) (hAB_eq ▸ (eqB.symm (σ₁ j)).2)
  exact hasBergeFulkersonCover_of_disjoint_oneFactors hcubic
    (hmatch_oneFactor σ₀) (hmatch_oneFactor σ₁) hdisj

/-! ### Girth `≥ 5`, Cyclic `5`-Edge-Connectivity, and Moore Lower Bound `|V| ≥ 10` -/

theorem no_short_closedTrail_of_no_small_cuts
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hcard8 : 8 ≤ Fintype.card V)
    (h3ec : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges G S).card)
    (hno3 : ∀ S : Finset V, (cutEdges G S).card = 3 → S.card ≤ 1 ∨ Sᶜ.card ≤ 1)
    (hno4 : ∀ S : Finset V, (cutEdges G S).card = 4 → S.card ≤ 3 ∨ Sᶜ.card ≤ 3) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ HasClosedTrailOfLength G m := by
  rintro m hm1 hm4 ⟨hnz, v, cEdge, hinj, hep⟩
  have : NeZero m := hnz
  let S : Finset V := Finset.univ.image v
  let Etr : Finset E := Finset.univ.image cEdge
  have hS_le : S.card ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_image_le
      _ = m := by rw [Finset.card_univ, ZMod.card m]
  have hE_card : Etr.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card m]
  have hE_sub : Etr ⊆ internalEdges G S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    rw [internalEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hv0 : v j ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ j)
    have hv1 : v (j + 1) ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ (j + 1))
    rcases hep j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hv0, h2 ▸ hv1⟩
    · exact ⟨h1 ▸ hv1, h2 ▸ hv0⟩
  have hm_int : m ≤ (internalEdges G S).card := by
    have := Finset.card_le_card hE_sub
    omega
  have hS_ge2 : 2 ≤ S.card := by
    have hne : S.Nonempty := ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    by_contra hlt2
    have hcard1 : S.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hint_emp : internalEdges G S = ∅ := by
      rw [hx, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [internalEdges, Finset.mem_filter, Finset.mem_singleton, Finset.mem_singleton] at he
      exact hcubic.1 e (he.2.1.trans he.2.2.symm)
    rw [hint_emp, Finset.card_empty] at hm_int
    omega
  have hSc_ge4 : 4 ≤ Sᶜ.card := by
    have := Finset.card_add_card_compl S; omega
  have h3 : 3 ≤ (cutEdges G S).card :=
    h3ec S (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  have hcut34 : (cutEdges G S).card = 3 ∨ (cutEdges G S).card = 4 := by omega
  rcases hcut34 with hc3 | hc4
  · rcases hno3 S hc3 with hle | hle <;> omega
  · rcases hno4 S hc4 with hle | hle <;> omega

theorem isCyclicallyFiveEdgeConnected_of_girth_five
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3ec : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges G S).card)
    (hno3 : ∀ S : Finset V, (cutEdges G S).card = 3 → S.card ≤ 1 ∨ Sᶜ.card ≤ 1)
    (hno4 : ∀ S : Finset V, (cutEdges G S).card = 4 → S.card ≤ 3 ∨ Sᶜ.card ≤ 3)
    (hgirth5 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ HasClosedTrailOfLength G m) :
    IsCyclicallyKEdgeConnected G 5 := by
  have four_le_of_cycle : ∀ {A : Finset V}, ContainsCycleIn G A → 4 ≤ A.card := by
    rintro A ⟨m, hnz, v, cEdge, hm1, hvA, hinj, hep⟩
    have : NeZero m := hnz
    have htr : HasClosedTrailOfLength G m := ⟨hnz, v, cEdge, hinj, hep⟩
    have hm5 : 5 ≤ m := by
      by_contra hlt5
      exact hgirth5 m hm1 (by omega) htr
    let Etr : Finset E := Finset.univ.image cEdge
    have hE_card : Etr.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card m]
    have hE_sub : Etr ⊆ internalEdges G A := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      rw [internalEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hep j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hvA j, h2 ▸ hvA (j + 1)⟩
      · exact ⟨h1 ▸ hvA (j + 1), h2 ▸ hvA j⟩
    have hint5 : 5 ≤ (internalEdges G A).card := by
      have := Finset.card_le_card hE_sub
      omega
    have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic A
    omega
  intro S hcycS hcycSc
  have hSc_eq : Finset.univ \ S = Sᶜ := by ext x; simp
  rw [hSc_eq] at hcycSc
  have hS4 : 4 ≤ S.card := four_le_of_cycle hcycS
  have hSc4 : 4 ≤ Sᶜ.card := four_le_of_cycle hcycSc
  have h3 : 3 ≤ (cutEdges G S).card :=
    h3ec S (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  by_contra hlt5
  have hc34 : (cutEdges G S).card = 3 ∨ (cutEdges G S).card = 4 := by omega
  rcases hc34 with hc3 | hc4
  · rcases hno3 S hc3 with hle | hle <;> omega
  · rcases hno4 S hc4 with hle | hle <;> omega

theorem ten_le_card_of_girth_five
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hsimple : IsSimpleOrientedGraph G) (htri : IsTriangleFreeOrientedGraph G)
    (hgirth5 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ HasClosedTrailOfLength G m)
    (hpos : 0 < Fintype.card V) :
    10 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  let other : V → E → V := fun v e => if G.src e = v then G.dst e else G.src e
  have hother_sym : ∀ {v : V} {e : E}, e ∈ incidentEdges G v →
      s(G.src e, G.dst e) = s(v, other v e) := by
    intro v e he
    rw [incidentEdges, Finset.mem_filter] at he
    dsimp [other]
    rcases he.2 with hdst | hsrc
    · have hne : G.src e ≠ v := fun hs => hcubic.1 e (hs.trans hdst.symm)
      simp only [hne, ↓reduceIte, hdst, Sym2.eq_swap]
    · simp only [hsrc, ↓reduceIte]
  have hother_ne : ∀ {v : V} {e : E}, e ∈ incidentEdges G v → other v e ≠ v := by
    intro v e he heq
    have h := hother_sym he
    rw [heq] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hcubic.1 e (h1.trans h2.symm)
  have hother_injOn : ∀ v : V, Set.InjOn (other v) (incidentEdges G v : Set E) := by
    intro v e₁ he₁ e₂ he₂ heq
    apply hsimple.2
    rw [hother_sym he₁, hother_sym he₂, heq]
  let N₁ : Finset V := (incidentEdges G v₀).image (other v₀)
  have hN1_card : N₁.card = 3 := by
    rw [Finset.card_image_of_injOn (hother_injOn v₀)]
    exact Finset.card_eq_three.mpr (hcubic.2 v₀)
  have hv₀_not_N1 : v₀ ∉ N₁ := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, he, heq⟩
    exact hother_ne he heq
  let S : Finset V := insert v₀ N₁
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem hv₀_not_N1, hN1_card]
  have hintS_eq : internalEdges G S = incidentEdges G v₀ := by
    ext f
    constructor
    · intro hf
      by_contra hnot_inc
      rw [internalEdges, Finset.mem_filter] at hf
      have hs_ne : G.src f ≠ v₀ := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      have hd_ne : G.dst f ≠ v₀ := fun h =>
        hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
      have hs_N1 : G.src f ∈ N₁ := (Finset.mem_insert.mp hf.2.1).resolve_left hs_ne
      have hd_N1 : G.dst f ∈ N₁ := (Finset.mem_insert.mp hf.2.2).resolve_left hd_ne
      rcases Finset.mem_image.mp hs_N1 with ⟨e₁, he₁, heq₁⟩
      rcases Finset.mem_image.mp hd_N1 with ⟨e₂, he₂, heq₂⟩
      exact htri v₀ (G.src f) (G.dst f) hs_ne.symm (hcubic.1 f) hd_ne.symm
        ⟨⟨e₁, by rw [hother_sym he₁, heq₁]⟩, ⟨f, rfl⟩, ⟨e₂, by rw [hother_sym he₂, heq₂]⟩⟩
    · intro hf
      have ho_N1 : other v₀ f ∈ N₁ := Finset.mem_image_of_mem (other v₀) hf
      have ho_S : other v₀ f ∈ S := Finset.mem_insert_of_mem ho_N1
      have hv₀_S : v₀ ∈ S := Finset.mem_insert_self v₀ N₁
      rw [internalEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Sym2.eq_iff.mp (hother_sym hf) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hv₀_S, h2 ▸ ho_S⟩
      · exact ⟨h1 ▸ ho_S, h2 ▸ hv₀_S⟩
  have hcutS_card : (cutEdges G S).card = 6 := by
    have hpar := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
    have hinc3 : (incidentEdges G v₀).card = 3 := Finset.card_eq_three.mpr (hcubic.2 v₀)
    rw [hintS_eq, hinc3] at hpar
    omega
  -- Map each `f ∈ cutEdges G S` to its `Sᶜ`-endpoint `scPt f`; no two cut edges share `scPt` by girth `≥ 5`!
  let sPt : E → V := fun f => if G.src f ∈ S then G.src f else G.dst f
  let scPt : E → V := fun f => if G.src f ∈ S then G.dst f else G.src f
  have hcut_pts : ∀ {f : E}, f ∈ cutEdges G S →
      sPt f ∈ N₁ ∧ scPt f ∈ Sᶜ ∧ s(G.src f, G.dst f) = s(sPt f, scPt f) := by
    intro f hf
    have hf_not_inc : f ∉ incidentEdges G v₀ := by
      rw [← hintS_eq]
      intro hint
      rcases edge_trichotomy_of_cut G S f with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
      · exact hno hf
      · exact hno hint
      · exact hno hint
    rcases (mem_cutEdges_iff G S f).mp hf with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
    · have hs_ne : G.src f ≠ v₀ := fun h =>
        hf_not_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      refine ⟨?_, ?_, ?_⟩
      · dsimp [sPt]; simp only [hsS, ↓reduceIte]
        exact (Finset.mem_insert.mp hsS).resolve_left hs_ne
      · dsimp [scPt]; simp only [hsS, ↓reduceIte]
        exact Finset.mem_compl.mpr hd_notS
      · dsimp [sPt, scPt]; simp only [hsS, ↓reduceIte]
    · have hd_ne : G.dst f ≠ v₀ := fun h =>
        hf_not_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
      refine ⟨?_, ?_, ?_⟩
      · dsimp [sPt]; simp only [hs_notS, ↓reduceIte]
        exact (Finset.mem_insert.mp hdS).resolve_left hd_ne
      · dsimp [scPt]; simp only [hs_notS, ↓reduceIte]
        exact Finset.mem_compl.mpr hs_notS
      · dsimp [sPt, scPt]; simp only [hs_notS, ↓reduceIte, Sym2.eq_swap]
  have hsc_inj : (cutEdges G S).card ≤ Sᶜ.card := by
    refine Finset.card_le_card_of_injOn scPt ?_ ?_
    · intro f hf
      exact (hcut_pts hf).2.1
    · intro f₁ hf₁ f₂ hf₂ hw_eq
      by_contra hne12
      obtain ⟨hy1_N1, hw_Sc, hsym_f1⟩ := hcut_pts hf₁
      obtain ⟨hy2_N1, _, hsym_f2⟩ := hcut_pts hf₂
      rw [← hw_eq] at hsym_f2
      have hy12_ne : sPt f₁ ≠ sPt f₂ := by
        intro hy_eq
        apply hne12
        apply hsimple.2
        rw [hsym_f1, hsym_f2, hy_eq]
      rcases Finset.mem_image.mp hy1_N1 with ⟨g₁, hg₁, hg1_eq⟩
      rcases Finset.mem_image.mp hy2_N1 with ⟨g₂, hg₂, hg2_eq⟩
      have hsym_g1 : s(G.src g₁, G.dst g₁) = s(v₀, sPt f₁) := by
        rw [hother_sym hg₁, hg1_eq]
      have hsym_g2 : s(G.src g₂, G.dst g₂) = s(v₀, sPt f₂) := by
        rw [hother_sym hg₂, hg2_eq]
      have hg12_ne : g₁ ≠ g₂ := by
        intro h; apply hy12_ne; rw [← hg1_eq, ← hg2_eq, h]
      have hg_not_cut : ∀ {g : E}, g ∈ incidentEdges G v₀ → g ∉ cutEdges G S := by
        intro g hg hcut
        have hint : g ∈ internalEdges G S := by rwa [hintS_eq]
        rcases edge_trichotomy_of_cut G S g with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
        · exact hno hcut
        · exact hno hint
        · exact hno hint
      have hg1_ne_f1 : g₁ ≠ f₁ := fun h => hg_not_cut hg₁ (h ▸ hf₁)
      have hg1_ne_f2 : g₁ ≠ f₂ := fun h => hg_not_cut hg₁ (h ▸ hf₂)
      have hg2_ne_f1 : g₂ ≠ f₁ := fun h => hg_not_cut hg₂ (h ▸ hf₁)
      have hg2_ne_f2 : g₂ ≠ f₂ := fun h => hg_not_cut hg₂ (h ▸ hf₂)
      -- Exhibit the `4`-cycle `(v₀, sPt f₁, scPt f₁, sPt f₂)` with edges `(g₁, f₁, f₂, g₂)`
      let vCyc : ZMod 4 → V := ![v₀, sPt f₁, scPt f₁, sPt f₂]
      let eCyc : ZMod 4 → E := ![g₁, f₁, f₂, g₂]
      have heCyc_inj : Function.Injective eCyc := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (exfalso; dsimp [eCyc] at hij; first
              | exact hg1_ne_f1 hij
              | exact hg1_ne_f2 hij
              | exact hg12_ne hij
              | exact hg1_ne_f1 hij.symm
              | exact hne12 hij
              | exact hg2_ne_f1 hij.symm
              | exact hg1_ne_f2 hij.symm
              | exact hne12 hij.symm
              | exact hg2_ne_f2 hij.symm
              | exact hg12_ne hij.symm
              | exact hg2_ne_f1 hij
              | exact hg2_ne_f2 hij)
      have hep_of_sym : ∀ {e : E} {x y : V}, s(G.src e, G.dst e) = s(x, y) →
          (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x) :=
        fun h => Sym2.eq_iff.mp h
      have htrail4 : HasClosedTrailOfLength G 4 := by
        refine ⟨inferInstance, vCyc, eCyc, heCyc_inj, fun j => ?_⟩
        fin_cases j
        · exact hep_of_sym hsym_g1
        · exact hep_of_sym hsym_f1
        · exact hep_of_sym (hsym_f2.trans Sym2.eq_swap)
        · exact hep_of_sym (hsym_g2.trans Sym2.eq_swap)
      exact hgirth5 4 (by omega) (by omega) htrail4
  have hsum := Finset.card_add_card_compl S
  omega

/-! ### Unconditional Strong-Induction Reduction to Reduced Girth-`≥ 5` Snarks -/

/-- A finite oriented multigraph `G` is a **reduced girth-`≥ 5`, cyclically `5`-edge-connected
snark** (minimal counterexample class for the Berge–Fulkerson Conjecture):
loopless cubic, bridgeless, simple, order `|V| ≥ 10`, `3`-edge-connected with only trivial
(`1`-vertex) `3`-cuts and trivial (`2`-vertex / single-edge) `4`-cuts, girth `≥ 5`
(triangle-free and no closed distinct-edge trail of length `≤ 4`), cyclically `5`-edge-connected,
and non-`3`-edge-colorable (every two `1`-factors share an edge). -/
structure IsReducedGirthFiveSnark {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) : Prop where
  looplessCubic : IsLooplessCubic G
  bridgeless : IsBridgeless G
  ten_le_card : 10 ≤ Fintype.card V
  simple : IsSimpleOrientedGraph G
  threeEdgeConnected : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges G S).card
  threeCut_trivial : ∀ S : Finset V, (cutEdges G S).card = 3 → S.card = 1 ∨ Sᶜ.card = 1
  fourCut_trivial : ∀ S : Finset V, (cutEdges G S).card = 4 →
    S = ∅ ∨ Sᶜ = ∅ ∨ S.card = 2 ∨ Sᶜ.card = 2
  triangleFree : IsTriangleFreeOrientedGraph G
  no_short_closedTrail : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ HasClosedTrailOfLength G m
  cyclicallyFiveEdgeConnected : IsCyclicallyKEdgeConnected G 5
  not_threeEdgeColorable : ∀ M₀ M₁ : Finset E,
    IsOneFactor G M₀ → IsOneFactor G M₁ → (M₀ ∩ M₁).Nonempty

/-- **Unconditional Strong-Induction Reduction to Cyclically `5`-Edge-Connected Girth-`≥ 5` Snarks**:
If every `IsReducedGirthFiveSnark` admits a Berge–Fulkerson `6`-cover, then **every** finite
bridgeless loopless cubic multigraph `G` admits a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_snark_case
    (hsnark : ∀ {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : OrientedGraph V' E'),
      IsReducedGirthFiveSnark H → HasBergeFulkersonCover H)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (hcubic : IsLooplessCubic G) (hbr : IsBridgeless G) :
    HasBergeFulkersonCover G := by
  classical
  have main_ind : ∀ (n : ℕ)
      {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (H : OrientedGraph V' E'),
      Fintype.card V' = n → IsLooplessCubic H → IsBridgeless H → HasBergeFulkersonCover H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V' E' _ _ _ _ H hcard Hcubic Hbr
      have ih' : ∀ {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
          (K : OrientedGraph W F),
          Fintype.card W < Fintype.card V' →
          IsLooplessCubic K → IsBridgeless K → HasBergeFulkersonCover K := by
        intro W F _ _ _ _ K hlt Kcubic Kbr
        rw [hcard] at hlt
        exact ih (Fintype.card W) hlt K rfl Kcubic Kbr
      have heven : Fintype.card V' % 2 = 0 := even_card_vert_of_isLooplessCubic Hcubic
      -- 1. Empty graph `|V'| = 0`
      by_cases h0 : Fintype.card V' = 0
      · have : IsEmpty V' := Fintype.card_eq_zero_iff.mp h0
        exact hasBergeFulkersonCover_of_isEmpty H
      -- 2. Disconnected graph (`0`-edge-cut)
      by_cases h0cut : ∃ S : Finset V', S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges H S = ∅
      · rcases h0cut with ⟨S, hSne, hScne, hcut0⟩
        have hsum := Finset.card_add_card_compl S
        have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
        have hSc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr hScne
        have hltS : Fintype.card {v : V' // v ∈ S} < Fintype.card V' := by
          rw [Fintype.card_coe]; omega
        have hltSc : Fintype.card {v : V' // v ∈ Sᶜ} < Fintype.card V' := by
          rw [Fintype.card_coe]; omega
        have hcut0_c : cutEdges H Sᶜ = ∅ := by rw [cutEdges_compl_eq, hcut0]
        exact hasBergeFulkersonCover_of_zeroEdgeCut hcut0
          (ih' (zeroCutShoreGraph H S) hltS
            (zeroCutShoreGraph_isLooplessCubic Hcubic hcut0)
            (zeroCutShoreGraph_isBridgeless Hbr hcut0))
          (ih' (zeroCutShoreGraph H Sᶜ) hltSc
            (zeroCutShoreGraph_isLooplessCubic Hcubic hcut0_c)
            (zeroCutShoreGraph_isBridgeless Hbr hcut0_c))
      -- Now `H` is connected, hence `2`-edge-connected by `Hbr`!
      have h2ec : ∀ S : Finset V', S.Nonempty → Sᶜ.Nonempty → 2 ≤ (cutEdges H S).card := by
        intro S hSne hScne
        have hne_cut : (cutEdges H S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact h0cut ⟨S, hSne, hScne, hemp⟩
        exact two_le_cutEdges_of_nonempty_of_isBridgeless Hbr hne_cut
      -- 3. Base case `|V'| = 2`
      by_cases h2 : Fintype.card V' = 2
      · exact hasBergeFulkersonCover_of_card_eq_two Hcubic h2
      have hge4 : 4 ≤ Fintype.card V' := by omega
      -- 4. `2`-edge-cut reduction
      by_cases h2cut : ∃ S : Finset V', S.Nonempty ∧ Sᶜ.Nonempty ∧ (cutEdges H S).card = 2
      · rcases h2cut with ⟨S, hSne, hScne, hcut2⟩
        obtain ⟨e₁, e₂, hne12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2
        have hsum := Finset.card_add_card_compl S
        have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
        have hSc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr hScne
        have hltS : Fintype.card {v : V' // v ∈ S} < Fintype.card V' := by
          rw [Fintype.card_coe]; omega
        have hltSc : Fintype.card {v : V' // v ∈ Sᶜ} < Fintype.card V' := by
          rw [Fintype.card_coe]; omega
        have hcut_eq_c : cutEdges H Sᶜ = {e₁, e₂} := by rw [cutEdges_compl_eq, hcut_eq]
        exact hasBergeFulkersonCover_of_twoEdgeCut Hcubic Hbr hne12 hcut_eq
          (ih' _ hltS
            (twoCutShoreGraph_isLooplessCubic Hcubic Hbr hne12 hcut_eq)
            (twoCutShoreGraph_isBridgeless Hbr hne12 hcut_eq))
          (ih' _ hltSc
            (twoCutShoreGraph_isLooplessCubic Hcubic Hbr hne12 hcut_eq_c)
            (twoCutShoreGraph_isBridgeless Hbr hne12 hcut_eq_c))
      -- Now `H` is `3`-edge-connected and simple!
      have h3ec : ∀ S : Finset V', S.Nonempty → Sᶜ.Nonempty → 3 ≤ (cutEdges H S).card := by
        intro S hSne hScne
        have h2le := h2ec S hSne hScne
        have hne2 : (cutEdges H S).card ≠ 2 := fun h => h2cut ⟨S, hSne, hScne, h⟩
        omega
      have hsimple : IsSimpleOrientedGraph H :=
        isSimpleOrientedGraph_of_threeEdgeConnected Hcubic hge4 h3ec
      -- 5. Base case `|V'| = 4` (`K₄`)
      by_cases h4 : Fintype.card V' = 4
      · exact hasBergeFulkersonCover_of_card_eq_four Hcubic hsimple h4
      have hge6 : 6 ≤ Fintype.card V' := by omega
      -- 6. Non-trivial `3`-edge-cut reduction (`2 ≤ |S|, 2 ≤ |Sᶜ|`)
      by_cases h3cut : ∃ S : Finset V', (cutEdges H S).card = 3 ∧ 2 ≤ S.card ∧ 2 ≤ Sᶜ.card
      · rcases h3cut with ⟨S, hcut3, hS2, hSc2⟩
        have hsum := Finset.card_add_card_compl S
        have hltS : Fintype.card (Option {v : V' // v ∈ S}) < Fintype.card V' := by
          rw [Fintype.card_option, Fintype.card_coe]; omega
        have hltSc : Fintype.card (Option {v : V' // v ∈ Sᶜ}) < Fintype.card V' := by
          rw [Fintype.card_option, Fintype.card_coe]; omega
        have hcut3_c : (cutEdges H Sᶜ).card = 3 := by rw [cutEdges_compl_eq, hcut3]
        exact hasBergeFulkersonCover_of_threeEdgeCut hcut3
          (ih' (shoreQuotientGraph H S) hltS
            (shoreQuotientGraph_isLooplessCubic Hcubic hcut3)
            (shoreQuotientGraph_isBridgeless Hbr S))
          (ih' (shoreQuotientGraph H Sᶜ) hltSc
            (shoreQuotientGraph_isLooplessCubic Hcubic hcut3_c)
            (shoreQuotientGraph_isBridgeless Hbr Sᶜ))
      have hno3 : ∀ S : Finset V', (cutEdges H S).card = 3 → S.card ≤ 1 ∨ Sᶜ.card ≤ 1 := by
        intro S hcut3
        by_contra hnot
        exact h3cut ⟨S, hcut3, by omega, by omega⟩
      have htri : IsTriangleFreeOrientedGraph H :=
        isTriangleFree_of_no_nontrivial_threeCut Hcubic hge6 h3ec hno3
      -- 7. Base case `|V'| = 6` (`K₃,₃`)
      by_cases h6 : Fintype.card V' = 6
      · exact hasBergeFulkersonCover_of_card_eq_six Hcubic hsimple htri h6
      have hge8 : 8 ≤ Fintype.card V' := by omega
      -- 8. Non-trivial `4`-edge-cut reduction (`4 ≤ |S|, 4 ≤ |Sᶜ|`)
      by_cases h4cut : ∃ S : Finset V', (cutEdges H S).card = 4 ∧ 4 ≤ S.card ∧ 4 ≤ Sᶜ.card
      · rcases h4cut with ⟨S, hcut4, hS4, hSc4⟩
        exact hasBergeFulkersonCover_of_fourEdgeCut Hcubic h3ec hno3 hcut4 hS4 hSc4 ih'
      have hno4 : ∀ S : Finset V', (cutEdges H S).card = 4 → S.card ≤ 3 ∨ Sᶜ.card ≤ 3 := by
        intro S hcut4
        by_contra hnot
        exact h4cut ⟨S, hcut4, by omega, by omega⟩
      -- 9. Girth `≥ 5`, cyclic `5`-edge-connectivity, and Moore bound `10 ≤ |V'|`
      have hgirth5 : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ¬ HasClosedTrailOfLength H m :=
        no_short_closedTrail_of_no_small_cuts Hcubic hge8 h3ec hno3 hno4
      have hcyc5 : IsCyclicallyKEdgeConnected H 5 :=
        isCyclicallyFiveEdgeConnected_of_girth_five Hcubic h3ec hno3 hno4 hgirth5
      have hge10 : 10 ≤ Fintype.card V' :=
        ten_le_card_of_girth_five Hcubic hsimple htri hgirth5 (by omega)
      -- 10. `3`-edge-colorable graphs vs. reduced girth-`≥ 5` snarks
      by_cases h3col : ∃ M₀ M₁ : Finset E', IsOneFactor H M₀ ∧ IsOneFactor H M₁ ∧ M₀ ∩ M₁ = ∅
      · rcases h3col with ⟨M₀, M₁, hM0, hM1, hdisj⟩
        exact hasBergeFulkersonCover_of_disjoint_oneFactors Hcubic hM0 hM1 hdisj
      · refine hsnark H
          { looplessCubic := Hcubic
            bridgeless := Hbr
            ten_le_card := hge10
            simple := hsimple
            threeEdgeConnected := h3ec
            threeCut_trivial := fun S hc3 => by
              have hparS := three_mul_card_eq_two_mul_internalEdges_add_cutEdges Hcubic S
              have hparSc := three_mul_card_eq_two_mul_internalEdges_add_cutEdges Hcubic Sᶜ
              rw [cutEdges_compl_eq] at hparSc
              rcases hno3 S hc3 with hle | hle <;> omega
            fourCut_trivial := fun S hc4 => by
              have hparS := three_mul_card_eq_two_mul_internalEdges_add_cutEdges Hcubic S
              have hparSc := three_mul_card_eq_two_mul_internalEdges_add_cutEdges Hcubic Sᶜ
              rw [cutEdges_compl_eq] at hparSc
              by_cases hSe : S = ∅
              · exact Or.inl hSe
              · by_cases hSce : Sᶜ = ∅
                · exact Or.inr (Or.inl hSce)
                · have hSpos : 1 ≤ S.card :=
                    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
                  have hScpos : 1 ≤ Sᶜ.card :=
                    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSce)
                  rcases hno4 S hc4 with hle | hle
                  · exact Or.inr (Or.inr (Or.inl (by omega)))
                  · exact Or.inr (Or.inr (Or.inr (by omega)))
            triangleFree := htri
            no_short_closedTrail := hgirth5
            cyclicallyFiveEdgeConnected := hcyc5
            not_threeEdgeColorable := fun M₀ M₁ hM0 hM1 => by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact h3col ⟨M₀, M₁, hM0, hM1, hemp⟩ }
  exact main_ind (Fintype.card V) G rfl hcubic hbr

end TruthMines.BergeFulkersonConjecture
