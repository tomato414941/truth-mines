import TruthMines.BergeFulkersonConjecture.PhaseBOddCuts

/-!
# Cut Reductions for the Berge–Fulkerson Conjecture (`0`-, `2`-, and `3`-Edge-Cut Gluing)

Proves the unconditional `S_6` fiber-alignment lemmas and non-weakening `0`-edge-cut, `2`-edge-cut
(including digon elimination), and `3`-edge-cut (including triangle contraction) gluing theorems on
finite bridgeless loopless cubic oriented multigraphs `OrientedGraph V E`:
- `permuteBergeFulkersonCover`, `exists_perm_aligning_pair`, and
  `exists_perm_aligning_three_pairs`: `S_6` equivariance and transitive alignment of `2`-element
  matching-index fibers and `3`-pair partitions of `Fin 6`.
- `hasBergeFulkersonCover_of_isEmpty` and `hasBergeFulkersonCover_of_zeroEdgeCut`: empty base case
  and disconnected `0`-cut gluing.
- `twoCutEndpoints_ne_of_isBridgeless` and `hasBergeFulkersonCover_of_twoEdgeCut`: proves that the
  two endpoints of any `2`-edge cut on either shore of a bridgeless loopless cubic multigraph are
  distinct, that closing each shore by a single replacement edge preserves `IsBridgeless` and
  `IsLooplessCubic`, and that `6`-covers of the two strictly smaller shore graphs glue to a
  `6`-cover of `G`.
- `shoreQuotientGraph_isLooplessCubic`, `shoreQuotientGraph_isBridgeless`, and
  `hasBergeFulkersonCover_of_threeEdgeCut`: proves that across any `3`-edge cut `(S, V \ S)`,
  `shoreQuotientGraph G S` and `shoreQuotientGraph G Sᶜ` are bridgeless loopless cubic multigraphs
  whose `6`-covers glue across `∂_G(S)` via `exists_perm_aligning_three_pairs`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### `IsLooplessCubic` Criterion and Cut Complement Symmetry -/

lemma isLooplessCubic_of_card_incidentEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (hdeg : ∀ v : V, (incidentEdges G v).card = 3) :
    IsLooplessCubic G :=
  ⟨hloop, fun v => Finset.card_eq_three.mp (hdeg v)⟩

lemma crossesCut_compl_iff {V E : Type} [Fintype V] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (e : E) :
    CrossesCut G Sᶜ e ↔ CrossesCut G S e := by
  simp only [CrossesCut, Finset.mem_compl]
  tauto

lemma cutEdges_compl_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G Sᶜ = cutEdges G S := by
  ext e
  rw [mem_cutEdges_iff, mem_cutEdges_iff, crossesCut_compl_iff]

lemma edge_trichotomy_of_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : E) :
    (e ∈ internalEdges G S ∧ e ∉ internalEdges G Sᶜ ∧ e ∉ cutEdges G S) ∨
    (e ∉ internalEdges G S ∧ e ∈ internalEdges G Sᶜ ∧ e ∉ cutEdges G S) ∨
    (e ∉ internalEdges G S ∧ e ∉ internalEdges G Sᶜ ∧ e ∈ cutEdges G S) := by
  by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
    simp [internalEdges, mem_cutEdges_iff, CrossesCut, hs, hd]

/-! ### `S_6` Permutation Invariance and `2`-Element Fiber Alignment -/

/-- Permuting the six `1`-factors of a Berge–Fulkerson `6`-cover preserves both `1`-factorhood and
exact double coverage. -/
theorem permuteBergeFulkersonCover
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 6 → Finset E}
    (hM : ∀ i : Fin 6, IsOneFactor G (M i))
    (hcov : ∀ e : E, ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M i)).card = 2)
    (σ : Equiv.Perm (Fin 6)) :
    (∀ i : Fin 6, IsOneFactor G (M (σ i))) ∧
    (∀ e : E, ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M (σ i))).card = 2) := by
  refine ⟨fun i => hM (σ i), fun e => ?_⟩
  have hbij :
      ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M (σ i))).card =
        ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M i)).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
      simpa using (Finset.mem_filter.mp hj).2
  rw [hbij, hcov e]

/-- Any two `2`-element subsets `P, Q ⊆ Fin 6` are conjugate under a permutation
`σ : Equiv.Perm (Fin 6)` (`i ∈ Q ↔ σ i ∈ P`). -/
theorem exists_perm_aligning_pair
    (P Q : Finset (Fin 6)) (hP : P.card = 2) (hQ : Q.card = 2) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, i ∈ Q ↔ σ i ∈ P := by
  let e₁ : {i : Fin 6 // i ∈ Q} ≃ {i : Fin 6 // i ∈ P} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hQ, hP])
  let e₂ : {i : Fin 6 // i ∈ Qᶜ} ≃ {i : Fin 6 // i ∈ Pᶜ} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
        Fintype.card_fin, hQ, hP])
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := fun i =>
        if hi : i ∈ Q then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j =>
        if hj : j ∈ P then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ Q
        · simp only [hi, ↓reduceDIte, (e₁ ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnotP : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ P :=
            Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp only [hi, ↓reduceDIte, hnotP, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases hj : j ∈ P
        · simp only [hj, ↓reduceDIte, (e₁.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnotQ : (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ Q :=
            Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp only [hj, ↓reduceDIte, hnotQ, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ Q
  · simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, (e₁ ⟨i, hi⟩).2]
  · have hnotP : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ P :=
      Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
    simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, hnotP]

/-- Any two ordered partitions `P, Q : Fin 3 → Finset (Fin 6)` of `Fin 6` into three pairwise
disjoint `2`-element pairs are simultaneously aligned by some `σ : Equiv.Perm (Fin 6)`. -/
theorem exists_perm_aligning_three_pairs
    (P Q : Fin 3 → Finset (Fin 6))
    (hP_card : ∀ j : Fin 3, (P j).card = 2)
    (hP_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hQ_card : ∀ j : Fin 3, (Q j).card = 2)
    (hQ_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂)) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ (j : Fin 3) (i : Fin 6), i ∈ Q j ↔ σ i ∈ P j := by
  have hcover : ∀ (R : Fin 3 → Finset (Fin 6)),
      (∀ j : Fin 3, (R j).card = 2) →
      (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (R j₁) (R j₂)) →
      ∀ i : Fin 6, i ∉ R 0 → i ∉ R 1 → i ∈ R 2 := by
    intro R hRc hRd i hn0 hn1
    have hunion : R 0 ∪ R 1 ∪ R 2 = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hd01 : Disjoint (R 0) (R 1) := hRd 0 1 (by decide)
      have hd012 : Disjoint (R 0 ∪ R 1) (R 2) :=
        Finset.disjoint_union_left.mpr ⟨hRd 0 2 (by decide), hRd 1 2 (by decide)⟩
      rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        hRc 0, hRc 1, hRc 2, Fintype.card_fin]
    have hm : i ∈ R 0 ∪ R 1 ∪ R 2 := by rw [hunion]; exact Finset.mem_univ i
    simp only [Finset.mem_union, hn0, hn1, or_self, false_or] at hm
    exact hm
  have hQ2 := hcover Q hQ_card hQ_disj
  have hP2 := hcover P hP_card hP_disj
  let eqv : ∀ j : Fin 3, {i : Fin 6 // i ∈ Q j} ≃ {i : Fin 6 // i ∈ P j} :=
    fun j => Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hQ_card j, hP_card j])
  let toF : Fin 6 → Fin 6 := fun i =>
    if h0 : i ∈ Q 0 then (eqv 0 ⟨i, h0⟩).1
    else if h1 : i ∈ Q 1 then (eqv 1 ⟨i, h1⟩).1
    else (eqv 2 ⟨i, hQ2 i h0 h1⟩).1
  let invF : Fin 6 → Fin 6 := fun k =>
    if h0 : k ∈ P 0 then (eqv 0).symm ⟨k, h0⟩ |>.1
    else if h1 : k ∈ P 1 then (eqv 1).symm ⟨k, h1⟩ |>.1
    else (eqv 2).symm ⟨k, hP2 k h0 h1⟩ |>.1
  have htoF_mem : ∀ (j : Fin 3) (i : Fin 6) (hi : i ∈ Q j), toF i = (eqv j ⟨i, hi⟩).1 := by
    intro j i hi
    fin_cases j
    · change i ∈ Q 0 at hi; simp only [toF, hi, ↓reduceDIte]; rfl
    · change i ∈ Q 1 at hi
      have hn0 : i ∉ Q 0 := Finset.disjoint_right.mp (hQ_disj 0 1 (by decide)) hi
      simp only [toF, hn0, hi, ↓reduceDIte]; rfl
    · change i ∈ Q 2 at hi
      have hn0 : i ∉ Q 0 := Finset.disjoint_right.mp (hQ_disj 0 2 (by decide)) hi
      have hn1 : i ∉ Q 1 := Finset.disjoint_right.mp (hQ_disj 1 2 (by decide)) hi
      simp only [toF, hn0, hn1, ↓reduceDIte]; rfl
  have hinvF_mem : ∀ (j : Fin 3) (k : Fin 6) (hk : k ∈ P j), invF k = ((eqv j).symm ⟨k, hk⟩).1 := by
    intro j k hk
    fin_cases j
    · change k ∈ P 0 at hk; simp only [invF, hk, ↓reduceDIte]; rfl
    · change k ∈ P 1 at hk
      have hn0 : k ∉ P 0 := Finset.disjoint_right.mp (hP_disj 0 1 (by decide)) hk
      simp only [invF, hn0, hk, ↓reduceDIte]; rfl
    · change k ∈ P 2 at hk
      have hn0 : k ∉ P 0 := Finset.disjoint_right.mp (hP_disj 0 2 (by decide)) hk
      have hn1 : k ∉ P 1 := Finset.disjoint_right.mp (hP_disj 1 2 (by decide)) hk
      simp only [invF, hn0, hn1, ↓reduceDIte]; rfl
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := toF
      invFun := invF
      left_inv := fun i => by
        by_cases h0 : i ∈ Q 0
        · rw [htoF_mem 0 i h0, hinvF_mem 0 _ (eqv 0 ⟨i, h0⟩).2]; simp
        · by_cases h1 : i ∈ Q 1
          · rw [htoF_mem 1 i h1, hinvF_mem 1 _ (eqv 1 ⟨i, h1⟩).2]; simp
          · have h2 := hQ2 i h0 h1
            rw [htoF_mem 2 i h2, hinvF_mem 2 _ (eqv 2 ⟨i, h2⟩).2]; simp
      right_inv := fun k => by
        by_cases h0 : k ∈ P 0
        · rw [hinvF_mem 0 k h0, htoF_mem 0 _ ((eqv 0).symm ⟨k, h0⟩).2]; simp
        · by_cases h1 : k ∈ P 1
          · rw [hinvF_mem 1 k h1, htoF_mem 1 _ ((eqv 1).symm ⟨k, h1⟩).2]; simp
          · have h2 := hP2 k h0 h1
            rw [hinvF_mem 2 k h2, htoF_mem 2 _ ((eqv 2).symm ⟨k, h2⟩).2]; simp }
  refine ⟨σ, fun j i => ?_⟩
  constructor
  · intro hi
    change toF i ∈ P j
    rw [htoF_mem j i hi]
    exact (eqv j ⟨i, hi⟩).2
  · intro hσ
    change toF i ∈ P j at hσ
    have hinv : invF (toF i) = i := σ.left_inv i
    rw [← hinv, hinvF_mem j (toF i) hσ]
    exact ((eqv j).symm ⟨toF i, hσ⟩).2

/-! ### Base Case (`IsEmpty V`) and `0`-Edge-Cut (Disconnected Component) Gluing -/

/-- The empty oriented graph on an empty vertex type admits a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_isEmpty
    {V E : Type} [IsEmpty V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) :
    HasBergeFulkersonCover G :=
  ⟨fun _ => ∅, fun _ v => IsEmpty.elim ‹IsEmpty V› v, fun e => IsEmpty.elim ‹IsEmpty V› (G.src e)⟩

/-- Induced shore multigraph `G[S]` when `cutEdges G S = ∅`. -/
def zeroCutShoreGraph {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    OrientedGraph {v : V // v ∈ S} {e : E // e ∈ internalEdges G S} where
  src e := ⟨G.src e.1, (Finset.mem_filter.mp e.2).2.1⟩
  dst e := ⟨G.dst e.1, (Finset.mem_filter.mp e.2).2.2⟩

theorem zeroCutShoreGraph_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {S : Finset V} (hcut0 : cutEdges G S = ∅) :
    IsLooplessCubic (zeroCutShoreGraph G S) := by
  refine isLooplessCubic_of_card_incidentEdges ?_ ?_
  · intro e heq
    exact hcubic.1 e.1 (congrArg Subtype.val heq)
  · intro v
    have hbij : (incidentEdges (zeroCutShoreGraph G S) v).card = (incidentEdges G v.1).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
          true_and, Subtype.ext_iff] at he ⊢
        exact he
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro b hb
        have hb_int : b ∈ internalEdges G S := by
          simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          by_contra hnot_int
          simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_int
          have hcut : b ∈ cutEdges G S := by
            rw [mem_cutEdges_iff]
            rcases hb with hdst | hsrc
            · exact Or.inr ⟨fun hs => hnot_int ⟨hs, hdst ▸ v.2⟩, hdst ▸ v.2⟩
            · exact Or.inl ⟨hsrc ▸ v.2, fun hd => hnot_int ⟨hsrc ▸ v.2, hd⟩⟩
          rw [hcut0] at hcut
          exact Finset.notMem_empty b hcut
        refine ⟨⟨b, hb_int⟩, ?_, rfl⟩
        simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
          true_and, Subtype.ext_iff] at hb ⊢
        exact hb
    rw [hbij, card_incidentEdges_of_isLooplessCubic hcubic v.1]

theorem zeroCutShoreGraph_isBridgeless
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {S : Finset V} (hcut0 : cutEdges G S = ∅) :
    IsBridgeless (zeroCutShoreGraph G S) := by
  intro T e₀ hcross
  let TV : Finset V := T.image Subtype.val
  have hmem_TV : ∀ u : {v : V // v ∈ S}, u.1 ∈ TV ↔ u ∈ T := by
    intro u
    simp only [TV, Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwu⟩ => Subtype.ext hwu ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  have hcrossG : CrossesCut G TV e₀.1 := by
    dsimp [CrossesCut, zeroCutShoreGraph] at hcross
    rw [← hmem_TV, ← hmem_TV] at hcross
    exact hcross
  obtain ⟨e', he'_ne, hcross'⟩ := hbr TV e₀.1 hcrossG
  have he'_int : e' ∈ internalEdges G S := by
    have hTV_sub : TV ⊆ S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
    by_contra hnot_int
    have he'_cut : e' ∈ cutEdges G S := by
      rw [mem_cutEdges_iff]
      rcases hcross' with ⟨hsT, _⟩ | ⟨_, hdT⟩
      · exact Or.inl ⟨hTV_sub hsT, fun hdS =>
          hnot_int (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTV_sub hsT, hdS⟩)⟩
      · exact Or.inr ⟨fun hsS =>
          hnot_int (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS, hTV_sub hdT⟩), hTV_sub hdT⟩
    rw [hcut0] at he'_cut
    exact Finset.notMem_empty e' he'_cut
  refine ⟨⟨e', he'_int⟩, fun h => he'_ne (congrArg Subtype.val h), ?_⟩
  dsimp [CrossesCut, zeroCutShoreGraph]
  rw [← hmem_TV, ← hmem_TV]
  exact hcross'

/-- **`0`-Edge-Cut Gluing Theorem**:
if `cutEdges G S = ∅` and both `zeroCutShoreGraph G S` and `zeroCutShoreGraph G Sᶜ` admit
Berge–Fulkerson `6`-covers, then `G` admits a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_zeroEdgeCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} (hcut0 : cutEdges G S = ∅)
    (hcovS : HasBergeFulkersonCover (zeroCutShoreGraph G S))
    (hcovSc : HasBergeFulkersonCover (zeroCutShoreGraph G Sᶜ)) :
    HasBergeFulkersonCover G := by
  rcases hcovS with ⟨MS, hMS_one, hMS_cov⟩
  rcases hcovSc with ⟨MSc, hMSc_one, hMSc_cov⟩
  let M : Fin 6 → Finset E :=
    fun i => (MS i).image Subtype.val ∪ (MSc i).image Subtype.val
  refine ⟨M, ?_, ?_⟩
  · intro i v
    by_cases hvS : v ∈ S
    · have hsub_eq :
          incidentEdges G v ∩ M i =
            (incidentEdges (zeroCutShoreGraph G S) ⟨v, hvS⟩ ∩ MS i).image Subtype.val := by
        ext e
        simp only [M, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hinc, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
          · refine ⟨a, ⟨?_, ha⟩, rfl⟩
            simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
              true_and, Subtype.ext_iff] at hinc ⊢
            exact hinc
          · exfalso
            have hb_sc := (Finset.mem_filter.mp b.2).2
            simp only [Finset.mem_compl] at hb_sc
            simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            rcases hinc with h1 | h2
            · exact hb_sc.2 (h1 ▸ hvS)
            · exact hb_sc.1 (h2 ▸ hvS)
        · rintro ⟨a, ⟨hincA, haM⟩, rfl⟩
          refine ⟨?_, Or.inl ⟨a, haM, rfl⟩⟩
          simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
            true_and, Subtype.ext_iff] at hincA ⊢
          exact hincA
      rw [hsub_eq, Finset.card_image_of_injective _ Subtype.val_injective, hMS_one i ⟨v, hvS⟩]
    · have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
      have hsub_eq :
          incidentEdges G v ∩ M i =
            (incidentEdges (zeroCutShoreGraph G Sᶜ) ⟨v, hvSc⟩ ∩ MSc i).image Subtype.val := by
        ext e
        simp only [M, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hinc, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
          · exfalso
            have ha_s := (Finset.mem_filter.mp a.2).2
            simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            rcases hinc with h1 | h2
            · exact hvS (h1 ▸ ha_s.2)
            · exact hvS (h2 ▸ ha_s.1)
          · refine ⟨b, ⟨?_, hb⟩, rfl⟩
            simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
              true_and, Subtype.ext_iff] at hinc ⊢
            exact hinc
        · rintro ⟨b, ⟨hincB, hbM⟩, rfl⟩
          refine ⟨?_, Or.inr ⟨b, hbM, rfl⟩⟩
          simp only [incidentEdges, zeroCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
            true_and, Subtype.ext_iff] at hincB ⊢
          exact hincB
      rw [hsub_eq, Finset.card_image_of_injective _ Subtype.val_injective, hMSc_one i ⟨v, hvSc⟩]
  · intro e
    rcases edge_trichotomy_of_cut G S e with ⟨heS, heSc, _⟩ | ⟨heS, heSc, _⟩ | ⟨_, _, heCut⟩
    · have hiff : ∀ i : Fin 6, e ∈ M i ↔ ⟨e, heS⟩ ∈ MS i := by
        intro i
        simp only [M, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨a, ha, hae⟩ | ⟨b, _, hbe⟩)
          · have ha_eq : a = ⟨e, heS⟩ := Subtype.ext hae
            exact ha_eq ▸ ha
          · exact False.elim (heSc (hbe ▸ b.2))
        · intro h; exact Or.inl ⟨⟨e, heS⟩, h, rfl⟩
      simpa [hiff] using hMS_cov ⟨e, heS⟩
    · have hiff : ∀ i : Fin 6, e ∈ M i ↔ ⟨e, heSc⟩ ∈ MSc i := by
        intro i
        simp only [M, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨a, _, hae⟩ | ⟨b, hb, hbe⟩)
          · exact False.elim (heS (hae ▸ a.2))
          · have hb_eq : b = ⟨e, heSc⟩ := Subtype.ext hbe
            exact hb_eq ▸ hb
        · intro h; exact Or.inr ⟨⟨e, heSc⟩, h, rfl⟩
      simpa [hiff] using hMSc_cov ⟨e, heSc⟩
    · rw [hcut0] at heCut
      exact False.elim (Finset.notMem_empty e heCut)

/-! ### `3`-Edge-Cut Gluing via `shoreQuotientGraph` -/

/-- When `(cutEdges G S).card = 3`, `shoreQuotientGraph G S` is loopless cubic. -/
theorem shoreQuotientGraph_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {S : Finset V} (hcut3 : (cutEdges G S).card = 3) :
    IsLooplessCubic (shoreQuotientGraph G S) := by
  refine isLooplessCubic_of_card_incidentEdges (shoreQuotientGraph_loopless hcubic.1 S) ?_
  rintro (_ | v)
  · rw [incidentEdges_shoreQuotientGraph_none]
    have hbij :
        (Finset.univ.filter (fun e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S} =>
          e.1 ∈ cutEdges G S)).card = (cutEdges G S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro b hb
        exact ⟨⟨b, Finset.mem_union_right _ hb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    rw [hbij, hcut3]
  · rw [incidentEdges_shoreQuotientGraph_some]
    have hbij :
        (Finset.univ.filter (fun e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S} =>
          e.1 ∈ incidentEdges G v.1)).card = (incidentEdges G v.1).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro b hb
        have hbU : b ∈ internalEdges G S ∪ cutEdges G S := by
          rw [incidentEdges, Finset.mem_filter] at hb
          rcases hb.2 with hdst | hsrc
          · by_cases hs : G.src b ∈ S
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hs, hdst ▸ v.2⟩)
            · exact Finset.mem_union_right _
                ((mem_cutEdges_iff G S b).mpr (Or.inr ⟨hs, hdst ▸ v.2⟩))
          · by_cases hd : G.dst b ∈ S
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hsrc ▸ v.2, hd⟩)
            · exact Finset.mem_union_right _
                ((mem_cutEdges_iff G S b).mpr (Or.inl ⟨hsrc ▸ v.2, hd⟩))
        exact ⟨⟨b, hbU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    rw [hbij, card_incidentEdges_of_isLooplessCubic hcubic v.1]

/-- For every bridgeless graph `G` and every `S ⊆ V`, `shoreQuotientGraph G S` is bridgeless. -/
theorem shoreQuotientGraph_isBridgeless
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (S : Finset V) :
    IsBridgeless (shoreQuotientGraph G S) := by
  intro T e₀ hcross
  -- Lift `T ⊆ Option {v // v ∈ S}` to `TV ⊆ V`: include `v ∈ S` iff `some ⟨v, hv⟩ ∈ T`, and include `Sᶜ` iff `none ∈ T`!
  let TV : Finset V :=
    Finset.univ.filter (fun v : V =>
      if hv : v ∈ S then some ⟨v, hv⟩ ∈ T else none ∈ T)
  have hmem_TV : ∀ (v : V),
      (if hv : v ∈ S then some ⟨v, hv⟩ else none) ∈ T ↔ v ∈ TV := by
    intro v
    simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ S <;> simp [hv]
  have hcross_iff : ∀ e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S},
      CrossesCut (shoreQuotientGraph G S) T e ↔ CrossesCut G TV e.1 := by
    intro e
    dsimp [CrossesCut, shoreQuotientGraph]
    rw [hmem_TV (G.src e.1), hmem_TV (G.dst e.1)]
  obtain ⟨e', he'_ne, hcross'⟩ := hbr TV e₀.1 ((hcross_iff e₀).mp hcross)
  -- `e'` cannot have both endpoints in `Sᶜ` because all vertices of `Sᶜ` have the SAME membership in `TV` (`none ∈ T`)!
  have he'_memU : e' ∈ internalEdges G S ∪ cutEdges G S := by
    rcases edge_trichotomy_of_cut G S e' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact Finset.mem_union_left _ h1
    · exfalso
      simp only [internalEdges, Finset.mem_filter, Finset.mem_compl] at h2
      rcases h2 with ⟨_, hs_not, hd_not⟩
      have hsTV : G.src e' ∈ TV ↔ none ∈ T := by
        simp [TV, hs_not]
      have hdTV : G.dst e' ∈ TV ↔ none ∈ T := by
        simp [TV, hd_not]
      unfold CrossesCut at hcross'
      tauto
    · exact Finset.mem_union_right _ h3
  refine ⟨⟨e', he'_memU⟩, fun h => he'_ne (congrArg Subtype.val h),
    (hcross_iff ⟨e', he'_memU⟩).mpr hcross'⟩

/-- **`3`-Edge-Cut Gluing Theorem**:
if `(cutEdges G S).card = 3` on a loopless cubic multigraph `G` and both exterior contractions
`shoreQuotientGraph G S` and `shoreQuotientGraph G Sᶜ` admit Berge–Fulkerson `6`-covers, then `G`
admits a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_threeEdgeCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} (hcut3 : (cutEdges G S).card = 3)
    (hcovS : HasBergeFulkersonCover (shoreQuotientGraph G S))
    (hcovSc : HasBergeFulkersonCover (shoreQuotientGraph G Sᶜ)) :
    HasBergeFulkersonCover G := by
  rcases hcovS with ⟨MS, hMS_one, hMS_cov⟩
  rcases hcovSc with ⟨MSc0, hMSc0_one, hMSc0_cov⟩
  rcases Finset.card_eq_three.mp hcut3 with ⟨c₀, c₁, c₂, h01, h02, h12, hcut_eq⟩
  let ce : Fin 3 → E := ![c₀, c₁, c₂]
  have hce_mem : ∀ j : Fin 3, ce j ∈ cutEdges G S := by
    intro j
    rw [hcut_eq]
    fin_cases j <;> simp [ce]
  have hce_inj : Function.Injective ce := by
    intro j₁ j₂ heq
    fin_cases j₁ <;> fin_cases j₂ <;> simp [ce, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] at heq ⊢
  let ceS : Fin 3 → {e : E // e ∈ internalEdges G S ∪ cutEdges G S} :=
    fun j => ⟨ce j, Finset.mem_union_right _ (hce_mem j)⟩
  let ceSc : Fin 3 → {e : E // e ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ} :=
    fun j => ⟨ce j, Finset.mem_union_right _ (by rw [cutEdges_compl_eq]; exact hce_mem j)⟩
  let P : Fin 3 → Finset (Fin 6) :=
    fun j => Finset.univ.filter (fun i : Fin 6 => ceS j ∈ MS i)
  let Q : Fin 3 → Finset (Fin 6) :=
    fun j => Finset.univ.filter (fun i : Fin 6 => ceSc j ∈ MSc0 i)
  have hP_card : ∀ j : Fin 3, (P j).card = 2 := fun j => hMS_cov (ceS j)
  have hQ_card : ∀ j : Fin 3, (Q j).card = 2 := fun j => hMSc0_cov (ceSc j)
  have hP_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : ceS j₁ ∈ incidentEdges (shoreQuotientGraph G S) none ∩ MS i := by
      rw [Finset.mem_inter, incidentEdges_shoreQuotientGraph_none, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hce_mem j₁⟩, (Finset.mem_filter.mp hi1).2⟩
    have h2 : ceS j₂ ∈ incidentEdges (shoreQuotientGraph G S) none ∩ MS i := by
      rw [Finset.mem_inter, incidentEdges_shoreQuotientGraph_none, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hce_mem j₂⟩, (Finset.mem_filter.mp hi2).2⟩
    have hsub : ({ceS j₁, ceS j₂} : Finset _) ⊆
        incidentEdges (shoreQuotientGraph G S) none ∩ MS i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rw [Finset.mem_singleton.mp hx2]; exact h2
    have hne_ceS : ceS j₁ ≠ ceS j₂ := fun h => hne (hce_inj (congrArg Subtype.val h))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_ceS, hMS_one i none] at hle
    omega
  have hQ_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hmem_compl : ∀ j : Fin 3, ce j ∈ cutEdges G Sᶜ := by
      intro j; rw [cutEdges_compl_eq]; exact hce_mem j
    have h1 : ceSc j₁ ∈ incidentEdges (shoreQuotientGraph G Sᶜ) none ∩ MSc0 i := by
      rw [Finset.mem_inter, incidentEdges_shoreQuotientGraph_none, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hmem_compl j₁⟩, (Finset.mem_filter.mp hi1).2⟩
    have h2 : ceSc j₂ ∈ incidentEdges (shoreQuotientGraph G Sᶜ) none ∩ MSc0 i := by
      rw [Finset.mem_inter, incidentEdges_shoreQuotientGraph_none, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hmem_compl j₂⟩, (Finset.mem_filter.mp hi2).2⟩
    have hsub : ({ceSc j₁, ceSc j₂} : Finset _) ⊆
        incidentEdges (shoreQuotientGraph G Sᶜ) none ∩ MSc0 i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rw [Finset.mem_singleton.mp hx2]; exact h2
    have hne_ceSc : ceSc j₁ ≠ ceSc j₂ := fun h => hne (hce_inj (congrArg Subtype.val h))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_ceSc, hMSc0_one i none] at hle
    omega
  obtain ⟨σ, hσ_align⟩ :=
    exists_perm_aligning_three_pairs P Q hP_card hP_disj hQ_card hQ_disj
  let MSc : Fin 6 → Finset {e : E // e ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ} :=
    fun i => MSc0 (σ.symm i)
  have hMSc_perm := permuteBergeFulkersonCover hMSc0_one hMSc0_cov σ.symm
  have hMSc_one := hMSc_perm.1
  have hMSc_cov := hMSc_perm.2
  have hcut_agree : ∀ (e : E) (heS : e ∈ internalEdges G S ∪ cutEdges G S)
      (heSc : e ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ),
      e ∈ cutEdges G S → ∀ i : Fin 6, ⟨e, heS⟩ ∈ MS i ↔ ⟨e, heSc⟩ ∈ MSc i := by
    intro e heS heSc he_cut i
    rw [hcut_eq] at he_cut
    have hex_j : ∃ j : Fin 3, ce j = e := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_cut
      rcases he_cut with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rcases hex_j with ⟨j, hje⟩
    have hS_eq : (⟨e, heS⟩ : {x // x ∈ internalEdges G S ∪ cutEdges G S}) = ceS j :=
      Subtype.ext hje.symm
    have hSc_eq : (⟨e, heSc⟩ : {x // x ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ}) = ceSc j :=
      Subtype.ext hje.symm
    rw [hS_eq, hSc_eq]
    have hal := hσ_align j (σ.symm i)
    rw [Equiv.apply_symm_apply] at hal
    simp only [P, Q, MSc, Finset.mem_filter, Finset.mem_univ, true_and] at hal ⊢
    exact hal.symm
  let M : Fin 6 → Finset E :=
    fun i => (MS i).image Subtype.val ∪ (MSc i).image Subtype.val
  refine ⟨M, ?_, ?_⟩
  · intro i v
    by_cases hvS : v ∈ S
    · have hsub_eq :
          incidentEdges G v ∩ M i =
            (incidentEdges (shoreQuotientGraph G S) (some ⟨v, hvS⟩) ∩ MS i).image Subtype.val := by
        ext e
        rw [incidentEdges_shoreQuotientGraph_some]
        simp only [M, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hinc, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
          · exact ⟨a, ⟨hinc, ha⟩, rfl⟩
          · -- `b.1` is incident to `v ∈ S` and lies in `internalEdges G Sᶜ ∪ cutEdges G Sᶜ`, so `b.1 ∈ cutEdges G S`!
            have hb_cut : b.1 ∈ cutEdges G S := by
              rcases Finset.mem_union.mp b.2 with hintSc | hcutSc
              · exfalso
                simp only [internalEdges, Finset.mem_filter, Finset.mem_compl] at hintSc
                simp only [incidentEdges, Finset.mem_filter] at hinc
                rcases hinc.2 with h1 | h2
                · exact hintSc.2.2 (h1 ▸ hvS)
                · exact hintSc.2.1 (h2 ▸ hvS)
              · simpa only [cutEdges_compl_eq] using hcutSc
            let a : {x : E // x ∈ internalEdges G S ∪ cutEdges G S} :=
              ⟨b.1, Finset.mem_union_right _ hb_cut⟩
            have haM : a ∈ MS i := (hcut_agree b.1 a.2 b.2 hb_cut i).mpr hb
            exact ⟨a, ⟨hinc, haM⟩, rfl⟩
        · rintro ⟨a, ⟨hinc, haM⟩, rfl⟩
          exact ⟨hinc, Or.inl ⟨a, haM, rfl⟩⟩
      rw [hsub_eq, Finset.card_image_of_injective _ Subtype.val_injective,
        hMS_one i (some ⟨v, hvS⟩)]
    · have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
      have hsub_eq :
          incidentEdges G v ∩ M i =
            (incidentEdges (shoreQuotientGraph G Sᶜ) (some ⟨v, hvSc⟩) ∩ MSc i).image Subtype.val := by
        ext e
        rw [incidentEdges_shoreQuotientGraph_some]
        simp only [M, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hinc, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
          · have ha_cut : a.1 ∈ cutEdges G S := by
              rcases Finset.mem_union.mp a.2 with hintS | hcutS
              · exfalso
                simp only [internalEdges, Finset.mem_filter] at hintS
                simp only [incidentEdges, Finset.mem_filter] at hinc
                rcases hinc.2 with h1 | h2
                · exact hvS (h1 ▸ hintS.2.2)
                · exact hvS (h2 ▸ hintS.2.1)
              · exact hcutS
            let b : {x : E // x ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ} :=
              ⟨a.1, Finset.mem_union_right _ (by rw [cutEdges_compl_eq]; exact ha_cut)⟩
            have hbM : b ∈ MSc i := (hcut_agree a.1 a.2 b.2 ha_cut i).mp ha
            exact ⟨b, ⟨hinc, hbM⟩, rfl⟩
          · exact ⟨b, ⟨hinc, hb⟩, rfl⟩
        · rintro ⟨b, ⟨hinc, hbM⟩, rfl⟩
          exact ⟨hinc, Or.inr ⟨b, hbM, rfl⟩⟩
      rw [hsub_eq, Finset.card_image_of_injective _ Subtype.val_injective,
        hMSc_one i (some ⟨v, hvSc⟩)]
  · intro e
    rcases edge_trichotomy_of_cut G S e with ⟨heS, heSc, heCut⟩ | ⟨heS, heSc, heCut⟩ | ⟨_, _, heCut⟩
    · let a : {x : E // x ∈ internalEdges G S ∪ cutEdges G S} :=
        ⟨e, Finset.mem_union_left _ heS⟩
      have hiff : ∀ i : Fin 6, e ∈ M i ↔ a ∈ MS i := by
        intro i
        simp only [M, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨a', ha', hae⟩ | ⟨b, _, hbe⟩)
          · have ha_eq : a' = a := Subtype.ext hae
            exact ha_eq ▸ ha'
          · exfalso
            rcases Finset.mem_union.mp b.2 with h1 | h2
            · exact heSc (hbe ▸ h1)
            · have h2S : b.1 ∈ cutEdges G S := by simpa only [cutEdges_compl_eq] using h2
              exact heCut (hbe ▸ h2S)
        · intro h; exact Or.inl ⟨a, h, rfl⟩
      simpa [hiff] using hMS_cov a
    · let b : {x : E // x ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ} :=
        ⟨e, Finset.mem_union_left _ heSc⟩
      have hiff : ∀ i : Fin 6, e ∈ M i ↔ b ∈ MSc i := by
        intro i
        simp only [M, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨a', _, hae⟩ | ⟨b', hb', hbe⟩)
          · exfalso
            rcases Finset.mem_union.mp a'.2 with h1 | h2
            · exact heS (hae ▸ h1)
            · exact heCut (hae ▸ h2)
          · have hb_eq : b' = b := Subtype.ext hbe
            exact hb_eq ▸ hb'
        · intro h; exact Or.inr ⟨b, h, rfl⟩
      simpa [hiff] using hMSc_cov b
    · let a : {x : E // x ∈ internalEdges G S ∪ cutEdges G S} :=
        ⟨e, Finset.mem_union_right _ heCut⟩
      let b : {x : E // x ∈ internalEdges G Sᶜ ∪ cutEdges G Sᶜ} :=
        ⟨e, Finset.mem_union_right _ (by rw [cutEdges_compl_eq]; exact heCut)⟩
      have hiff : ∀ i : Fin 6, e ∈ M i ↔ a ∈ MS i := by
        intro i
        simp only [M, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨a', ha', hae⟩ | ⟨b', hb', hbe⟩)
          · have ha_eq : a' = a := Subtype.ext hae
            exact ha_eq ▸ ha'
          · have hb_eq : b' = b := Subtype.ext hbe
            have hbM : b ∈ MSc i := hb_eq ▸ hb'
            exact (hcut_agree e a.2 b.2 heCut i).mpr hbM
        · intro h; exact Or.inl ⟨a, h, rfl⟩
      simpa [hiff] using hMS_cov a

/-! ### `2`-Edge-Cut Endpoint Distinctness & Single-Edge Shore Closure Gluing -/

/-- Endpoint inside `S` of a cut edge `e ∈ cutEdges G S`. -/
def cutShoreEndpoint {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : E) (he : e ∈ cutEdges G S) :
    {v : V // v ∈ S} :=
  if hs : G.src e ∈ S then ⟨G.src e, hs⟩
  else ⟨G.dst e, by
    rcases (mem_cutEdges_iff G S e).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact False.elim (hs h1)
    · exact h2⟩

lemma cutShoreEndpoint_mem_incidentEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : E) (he : e ∈ cutEdges G S) :
    e ∈ incidentEdges G (cutShoreEndpoint G S e he).1 := by
  dsimp [cutShoreEndpoint]
  rw [incidentEdges, Finset.mem_filter]
  refine ⟨Finset.mem_univ e, ?_⟩
  split_ifs with hs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- In a bridgeless loopless cubic multigraph `G`, the two edges `e₁ ≠ e₂` of any `2`-edge cut
`cutEdges G S = {e₁, e₂}` have **distinct** endpoints in `S`. -/
theorem twoCutEndpoints_ne_of_isBridgeless
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hbr : IsBridgeless G)
    {S : Finset V} {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut_eq : cutEdges G S = {e₁, e₂}) :
    cutShoreEndpoint G S e₁ (by rw [hcut_eq]; simp) ≠
      cutShoreEndpoint G S e₂ (by rw [hcut_eq]; simp) := by
  intro heq
  have he1_cut : e₁ ∈ cutEdges G S := by rw [hcut_eq]; simp
  have he2_cut : e₂ ∈ cutEdges G S := by rw [hcut_eq]; simp
  let u₀ := (cutShoreEndpoint G S e₁ he1_cut).1
  have hu₀S : u₀ ∈ S := (cutShoreEndpoint G S e₁ he1_cut).2
  have he1_inc : e₁ ∈ incidentEdges G u₀ := cutShoreEndpoint_mem_incidentEdges G S e₁ he1_cut
  have he2_inc : e₂ ∈ incidentEdges G u₀ := by
    have h2 := cutShoreEndpoint_mem_incidentEdges G S e₂ he2_cut
    rw [← congrArg Subtype.val heq] at h2
    exact h2
  -- Extract the third edge `e₃` incident to `u₀`
  have hcard1 : (((incidentEdges G u₀).erase e₁).erase e₂).card = 1 := by
    have he2_er : e₂ ∈ (incidentEdges G u₀).erase e₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, he2_inc⟩
    rw [Finset.card_erase_of_mem he2_er, Finset.card_erase_of_mem he1_inc,
      card_incidentEdges_of_isLooplessCubic hcubic u₀]
  rcases Finset.card_eq_one.mp hcard1 with ⟨e₃, he3_eq⟩
  have he3_mem : e₃ ∈ ((incidentEdges G u₀).erase e₁).erase e₂ := by
    rw [he3_eq]; exact Finset.mem_singleton_self e₃
  have he3_ne2 : e₃ ≠ e₂ := (Finset.mem_erase.mp he3_mem).1
  have he3_ne1 : e₃ ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he3_mem).2).1
  have he3_inc : e₃ ∈ incidentEdges G u₀ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp he3_mem).2).2
  have he3_not_cut : e₃ ∉ cutEdges G S := by
    rw [hcut_eq]; simp [he3_ne1, he3_ne2]
  -- Both endpoints of `e₃` lie in `S`, and one is `u₀`, so the other lies in `S.erase u₀`!
  let S' : Finset V := S.erase u₀
  have hcross_e3 : CrossesCut G S' e₃ := by
    rw [incidentEdges, Finset.mem_filter] at he3_inc
    rcases he3_inc.2 with hdst | hsrc
    · have hsS : G.src e₃ ∈ S := by
        by_contra hs_not
        exact he3_not_cut ((mem_cutEdges_iff G S e₃).mpr (Or.inr ⟨hs_not, hdst ▸ hu₀S⟩))
      have hs_ne : G.src e₃ ≠ u₀ := fun h => hcubic.1 e₃ (h.trans hdst.symm)
      exact Or.inl ⟨Finset.mem_erase.mpr ⟨hs_ne, hsS⟩, by simp [S', hdst]⟩
    · have hdS : G.dst e₃ ∈ S := by
        by_contra hd_not
        exact he3_not_cut ((mem_cutEdges_iff G S e₃).mpr (Or.inl ⟨hsrc ▸ hu₀S, hd_not⟩))
      have hd_ne : G.dst e₃ ≠ u₀ := fun h => hcubic.1 e₃ (hsrc.trans h.symm)
      exact Or.inr ⟨by simp [S', hsrc], Finset.mem_erase.mpr ⟨hd_ne, hdS⟩⟩
  obtain ⟨e', he'_ne3, hcross'⟩ := hbr S' e₃ hcross_e3
  -- Show no edge `e' ≠ e₃` can cross `S'`!
  have hinc_u0_sub : incidentEdges G u₀ ⊆ {e₁, e₂, e₃} := by
    intro f hf
    by_cases hf1 : f = e₁
    · simp [hf1]
    · by_cases hf2 : f = e₂
      · simp [hf2]
      · have hfm : f ∈ ((incidentEdges G u₀).erase e₁).erase e₂ :=
          Finset.mem_erase.mpr ⟨hf2, Finset.mem_erase.mpr ⟨hf1, hf⟩⟩
        rw [he3_eq, Finset.mem_singleton] at hfm
        simp [hfm]
  have not_cross_of_cut : ∀ {f : E}, f ∈ cutEdges G S → f ∈ incidentEdges G u₀ → ¬ CrossesCut G S' f := by
    intro f hf_cut hf_inc hcr
    rw [incidentEdges, Finset.mem_filter] at hf_inc
    rcases (mem_cutEdges_iff G S f).mp hf_cut with ⟨hsS, hd_notS⟩ | ⟨hs_notS, hdS⟩
    · have hs_u0 : G.src f = u₀ := by
        rcases hf_inc.2 with h1 | h2
        · exact False.elim (hd_notS (h1 ▸ hu₀S))
        · exact h2
      rcases hcr with ⟨hsS', _⟩ | ⟨_, hdS'⟩
      · exact (Finset.mem_erase.mp hsS').1 hs_u0
      · exact hd_notS (Finset.erase_subset u₀ S hdS')
    · have hd_u0 : G.dst f = u₀ := by
        rcases hf_inc.2 with h1 | h2
        · exact h1
        · exact False.elim (hs_notS (h2 ▸ hu₀S))
      rcases hcr with ⟨hsS', _⟩ | ⟨_, hdS'⟩
      · exact hs_notS (Finset.erase_subset u₀ S hsS')
      · exact (Finset.mem_erase.mp hdS').1 hd_u0
  by_cases he'_inc : e' ∈ incidentEdges G u₀
  · have hmem3 := hinc_u0_sub he'_inc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
    rcases hmem3 with rfl | rfl | rfl
    · exact not_cross_of_cut he1_cut he1_inc hcross'
    · exact not_cross_of_cut he2_cut he2_inc hcross'
    · exact he'_ne3 rfl
  · -- Neither endpoint of `e'` is `u₀`, so `e' ∈ S' ↔ e' ∈ S`, meaning `CrossesCut G S e'`!
    have hs_ne : G.src e' ≠ u₀ := fun h =>
      he'_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    have hd_ne : G.dst e' ≠ u₀ := fun h =>
      he'_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hcrS : CrossesCut G S e' := by
      unfold CrossesCut at hcross' ⊢
      simp only [S', Finset.mem_erase] at hcross'
      rcases hcross' with ⟨⟨_, hs⟩, hd⟩ | ⟨hs, _, hd⟩
      · exact Or.inl ⟨hs, fun hdS => hd ⟨hd_ne, hdS⟩⟩
      · exact Or.inr ⟨fun hsS => hs ⟨hs_ne, hsS⟩, hd⟩
    have he'_cut : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hcrS
    rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he'_cut
    rcases he'_cut with rfl | rfl
    · exact he'_inc he1_inc
    · exact he'_inc he2_inc

/-- Shore multigraph `twoCutShoreGraph G S u₁ u₂` obtained on `S` across a `2`-edge cut by closing
the two distinct shore endpoints `u₁ ≠ u₂` with one synthetic edge `none`. -/
def twoCutShoreGraph {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u₁ u₂ : {v : V // v ∈ S}) :
    OrientedGraph {v : V // v ∈ S} (Option {e : E // e ∈ internalEdges G S}) where
  src
    | none => u₁
    | some e => ⟨G.src e.1, (Finset.mem_filter.mp e.2).2.1⟩
  dst
    | none => u₂
    | some e => ⟨G.dst e.1, (Finset.mem_filter.mp e.2).2.2⟩

lemma none_mem_incidentEdges_twoCutShoreGraph_iff
    {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) (u₁ u₂ v : {v : V // v ∈ S}) :
    none ∈ incidentEdges (twoCutShoreGraph G S u₁ u₂) v ↔ u₂ = v ∨ u₁ = v := by
  rw [incidentEdges, Finset.mem_filter]
  simp [twoCutShoreGraph]

lemma eq_cutShoreEndpoint_of_mem_incidentEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (v : {v : V // v ∈ S})
    {f : E} (hf : f ∈ cutEdges G S) (hinc : f ∈ incidentEdges G v.1) :
    v = cutShoreEndpoint G S f hf := by
  apply Subtype.ext
  dsimp [cutShoreEndpoint]
  rw [incidentEdges, Finset.mem_filter] at hinc
  rcases (mem_cutEdges_iff G S f).mp hf with ⟨hsS, hd_not⟩ | ⟨hs_not, _⟩
  · simp only [hsS, ↓reduceDIte]
    rcases hinc.2 with h1 | h2
    · exact False.elim (hd_not (h1 ▸ v.2))
    · exact h2.symm
  · simp only [hs_not, ↓reduceDIte]
    rcases hinc.2 with h1 | h2
    · exact h1.symm
    · exact False.elim (hs_not (h2 ▸ v.2))

theorem twoCutShoreGraph_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hbr : IsBridgeless G)
    {S : Finset V} {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut_eq : cutEdges G S = {e₁, e₂}) :
    let u₁ := cutShoreEndpoint G S e₁ (by rw [hcut_eq]; simp)
    let u₂ := cutShoreEndpoint G S e₂ (by rw [hcut_eq]; simp)
    IsLooplessCubic (twoCutShoreGraph G S u₁ u₂) := by
  intro u₁ u₂
  have hu12 : u₁ ≠ u₂ := twoCutEndpoints_ne_of_isBridgeless hcubic hbr hne hcut_eq
  refine isLooplessCubic_of_card_incidentEdges ?_ ?_
  · rintro (_ | e)
    · exact hu12
    · exact fun h => hcubic.1 e.1 (congrArg Subtype.val h)
  · intro v
    have he1_cut : e₁ ∈ cutEdges G S := by rw [hcut_eq]; simp
    have he2_cut : e₂ ∈ cutEdges G S := by rw [hcut_eq]; simp
    have hcut_v : ∀ {f : E}, f ∈ cutEdges G S → f ∈ incidentEdges G v.1 →
        (f = e₁ ∧ v = u₁) ∨ (f = e₂ ∧ v = u₂) := by
      intro f hf hinc
      have hvf := eq_cutShoreEndpoint_of_mem_incidentEdges G S v hf hinc
      have hfm := hf
      rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hfm
      rcases hfm with rfl | rfl
      · exact Or.inl ⟨rfl, hvf⟩
      · exact Or.inr ⟨rfl, hvf⟩
    -- Map `incidentEdges (twoCutShoreGraph G S u₁ u₂) v` bijectively to `incidentEdges G v.1`!
    have hbij : (incidentEdges (twoCutShoreGraph G S u₁ u₂) v).card = (incidentEdges G v.1).card := by
      refine Finset.card_bij
        (fun x _ => match x with
          | some e => e.1
          | none => if v = u₁ then e₁ else e₂) ?_ ?_ ?_
      · intro x hx
        cases x with
        | some e =>
          simp only [incidentEdges, twoCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
            true_and, Subtype.ext_iff] at hx ⊢
          exact hx
        | none =>
          rw [none_mem_incidentEdges_twoCutShoreGraph_iff] at hx
          rcases hx with rfl | rfl
          · simp only [hu12.symm, ↓reduceIte]; exact cutShoreEndpoint_mem_incidentEdges G S e₂ he2_cut
          · simp only [↓reduceIte]; exact cutShoreEndpoint_mem_incidentEdges G S e₁ he1_cut
      · intro x₁ hx₁ x₂ hx₂ heq
        cases x₁ with
        | some a =>
          cases x₂ with
          | some b => exact congrArg some (Subtype.ext heq)
          | none =>
            exfalso
            have ha_not : a.1 ∉ cutEdges G S := by
              have hs := (Finset.mem_filter.mp a.2).2.1
              have hd := (Finset.mem_filter.mp a.2).2.2
              rw [mem_cutEdges_iff]; unfold CrossesCut; tauto
            dsimp at heq
            split_ifs at heq <;> { rw [heq] at ha_not; exact ha_not (by assumption) }
        | none =>
          cases x₂ with
          | some b =>
            exfalso
            have hb_not : b.1 ∉ cutEdges G S := by
              have hs := (Finset.mem_filter.mp b.2).2.1
              have hd := (Finset.mem_filter.mp b.2).2.2
              rw [mem_cutEdges_iff]; unfold CrossesCut; tauto
            dsimp at heq
            split_ifs at heq <;> { rw [← heq] at hb_not; exact hb_not (by assumption) }
          | none => rfl
      · intro b hb
        by_cases hb_int : b ∈ internalEdges G S
        · refine ⟨some ⟨b, hb_int⟩, ?_, rfl⟩
          simp only [incidentEdges, twoCutShoreGraph, Finset.mem_filter, Finset.mem_univ,
            true_and, Subtype.ext_iff] at hb ⊢
          exact hb
        · have hb_cut : b ∈ cutEdges G S := by
            rw [incidentEdges, Finset.mem_filter] at hb
            rw [mem_cutEdges_iff]
            simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb_int
            rcases hb.2 with h1 | h2
            · exact Or.inr ⟨fun hs => hb_int ⟨hs, h1 ▸ v.2⟩, h1 ▸ v.2⟩
            · exact Or.inl ⟨h2 ▸ v.2, fun hd => hb_int ⟨h2 ▸ v.2, hd⟩⟩
          rcases hcut_v hb_cut hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨none, ?_, by simp⟩
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff]; exact Or.inr rfl
          · refine ⟨none, ?_, by simp [hu12.symm]⟩
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff]; exact Or.inl rfl
    rw [hbij, card_incidentEdges_of_isLooplessCubic hcubic v.1]

/-- Across any `2`-edge cut `cutEdges G S = {e₁, e₂}` (`e₁ ≠ e₂`) of a bridgeless graph `G`,
closing the shore `S` with `none` between `u₁` and `u₂` preserves `IsBridgeless`. -/
theorem twoCutShoreGraph_isBridgeless
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {S : Finset V} {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut_eq : cutEdges G S = {e₁, e₂}) :
    let u₁ := cutShoreEndpoint G S e₁ (by rw [hcut_eq]; simp)
    let u₂ := cutShoreEndpoint G S e₂ (by rw [hcut_eq]; simp)
    IsBridgeless (twoCutShoreGraph G S u₁ u₂) := by
  intro u₁ u₂ T x₀ hcross
  have he1_cut : e₁ ∈ cutEdges G S := by rw [hcut_eq]; simp
  have he2_cut : e₂ ∈ cutEdges G S := by rw [hcut_eq]; simp
  let TV : Finset V := T.image Subtype.val
  have hmem_TV : ∀ u : {v : V // v ∈ S}, u.1 ∈ TV ↔ u ∈ T := by
    intro u
    simp only [TV, Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwu⟩ => Subtype.ext hwu ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  have hnot_TV_of_notS : ∀ {z : V}, z ∉ S → z ∉ TV := by
    intro z hz hTV
    rcases Finset.mem_image.mp hTV with ⟨w, _, rfl⟩
    exact hz w.2
  have hcut_cross_TV : ∀ (f : E) (hf : f ∈ cutEdges G S),
      CrossesCut G TV f ↔ cutShoreEndpoint G S f hf ∈ T := by
    intro f hf
    dsimp [cutShoreEndpoint]
    rcases (mem_cutEdges_iff G S f).mp hf with ⟨hsS, hd_not⟩ | ⟨hs_not, hdS⟩
    · simp only [hsS, ↓reduceDIte, ← hmem_TV]
      have hd_notTV : G.dst f ∉ TV := hnot_TV_of_notS hd_not
      unfold CrossesCut; tauto
    · simp only [hs_not, ↓reduceDIte, ← hmem_TV]
      have hs_notTV : G.src f ∉ TV := hnot_TV_of_notS hs_not
      unfold CrossesCut; tauto
  by_cases hu1T : u₁ ∈ T <;> by_cases hu2T : u₂ ∈ T
  · -- Both `u₁ ∈ T` and `u₂ ∈ T`: `none` does not cross `T`, use `TV ∪ Sᶜ` in `G`!
    cases x₀ with
    | none =>
      dsimp [CrossesCut, twoCutShoreGraph] at hcross
      tauto
    | some a₀ =>
      let TVc : Finset V := TV ∪ Sᶜ
      have hmem_TVc_of_S : ∀ u : {v : V // v ∈ S}, u.1 ∈ TVc ↔ u ∈ T := by
        intro u
        simp only [TVc, Finset.mem_union, Finset.mem_compl, u.2, not_true_eq_false, or_false,
          hmem_TV]
      have hcr_a0 : CrossesCut G TVc a₀.1 := by
        dsimp [CrossesCut, twoCutShoreGraph] at hcross
        rw [← hmem_TVc_of_S, ← hmem_TVc_of_S] at hcross
        exact hcross
      obtain ⟨e', he'_ne, hcr'⟩ := hbr TVc a₀.1 hcr_a0
      have he'_int : e' ∈ internalEdges G S := by
        rcases edge_trichotomy_of_cut G S e' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso
          simp only [internalEdges, Finset.mem_filter] at h2
          have hs : G.src e' ∈ TVc := Finset.mem_union_right _ h2.2.1
          have hd : G.dst e' ∈ TVc := Finset.mem_union_right _ h2.2.2
          unfold CrossesCut at hcr'; tauto
        · exfalso
          have h3m := h3
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h3m
          have hend_in : cutShoreEndpoint G S e' h3 ∈ T := by
            rcases h3m with rfl | rfl <;> assumption
          dsimp [cutShoreEndpoint] at hend_in
          rcases (mem_cutEdges_iff G S e').mp h3 with ⟨hsS, hd_not⟩ | ⟨hs_not, hdS⟩
          · simp only [hsS, ↓reduceDIte] at hend_in
            have hs : G.src e' ∈ TVc := Finset.mem_union_left _ ((hmem_TV ⟨G.src e', hsS⟩).mpr hend_in)
            have hd : G.dst e' ∈ TVc := Finset.mem_union_right _ (Finset.mem_compl.mpr hd_not)
            unfold CrossesCut at hcr'; tauto
          · simp only [hs_not, ↓reduceDIte] at hend_in
            have hs : G.src e' ∈ TVc := Finset.mem_union_right _ (Finset.mem_compl.mpr hs_not)
            have hd : G.dst e' ∈ TVc := Finset.mem_union_left _ ((hmem_TV ⟨G.dst e', hdS⟩).mpr hend_in)
            unfold CrossesCut at hcr'; tauto
      refine ⟨some ⟨e', he'_int⟩, fun h => he'_ne (congrArg Subtype.val (Option.some.inj h)), ?_⟩
      dsimp [CrossesCut, twoCutShoreGraph]
      rw [← hmem_TVc_of_S, ← hmem_TVc_of_S]
      exact hcr'
  · -- `u₁ ∈ T` and `u₂ ∉ T`: `none` crosses `T`!
    cases x₀ with
    | some a₀ =>
      exact ⟨none, by simp, Or.inl ⟨hu1T, hu2T⟩⟩
    | none =>
      have hcr1 : CrossesCut G TV e₁ := (hcut_cross_TV e₁ he1_cut).mpr hu1T
      obtain ⟨e', he'_ne1, hcr'⟩ := hbr TV e₁ hcr1
      have he'_int : e' ∈ internalEdges G S := by
        rcases edge_trichotomy_of_cut G S e' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso
          simp only [internalEdges, Finset.mem_filter, Finset.mem_compl] at h2
          have hs : G.src e' ∉ TV := hnot_TV_of_notS h2.2.1
          have hd : G.dst e' ∉ TV := hnot_TV_of_notS h2.2.2
          unfold CrossesCut at hcr'; tauto
        · exfalso
          have h3m := h3
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h3m
          rcases h3m with heq' | heq'
          · exact he'_ne1 heq'
          · rw [heq'] at hcr'
            exact hu2T ((hcut_cross_TV e₂ he2_cut).mp hcr')
      refine ⟨some ⟨e', he'_int⟩, by simp, ?_⟩
      dsimp [CrossesCut, twoCutShoreGraph]
      rw [← hmem_TV, ← hmem_TV]
      exact hcr'
  · -- `u₁ ∉ T` and `u₂ ∈ T`: `none` crosses `T`!
    cases x₀ with
    | some a₀ =>
      exact ⟨none, by simp, Or.inr ⟨hu1T, hu2T⟩⟩
    | none =>
      have hcr2 : CrossesCut G TV e₂ := (hcut_cross_TV e₂ he2_cut).mpr hu2T
      obtain ⟨e', he'_ne2, hcr'⟩ := hbr TV e₂ hcr2
      have he'_int : e' ∈ internalEdges G S := by
        rcases edge_trichotomy_of_cut G S e' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso
          simp only [internalEdges, Finset.mem_filter, Finset.mem_compl] at h2
          have hs : G.src e' ∉ TV := hnot_TV_of_notS h2.2.1
          have hd : G.dst e' ∉ TV := hnot_TV_of_notS h2.2.2
          unfold CrossesCut at hcr'; tauto
        · exfalso
          have h3m := h3
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h3m
          rcases h3m with heq' | heq'
          · rw [heq'] at hcr'
            exact hu1T ((hcut_cross_TV e₁ he1_cut).mp hcr')
          · exact he'_ne2 heq'
      refine ⟨some ⟨e', he'_int⟩, by simp, ?_⟩
      dsimp [CrossesCut, twoCutShoreGraph]
      rw [← hmem_TV, ← hmem_TV]
      exact hcr'
  · -- `u₁ ∉ T` and `u₂ ∉ T`: `none` does not cross `T`, use `TV` in `G`!
    cases x₀ with
    | none =>
      dsimp [CrossesCut, twoCutShoreGraph] at hcross
      tauto
    | some a₀ =>
      have hcr_a0 : CrossesCut G TV a₀.1 := by
        dsimp [CrossesCut, twoCutShoreGraph] at hcross
        rw [← hmem_TV, ← hmem_TV] at hcross
        exact hcross
      obtain ⟨e', he'_ne, hcr'⟩ := hbr TV a₀.1 hcr_a0
      have he'_int : e' ∈ internalEdges G S := by
        rcases edge_trichotomy_of_cut G S e' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso
          simp only [internalEdges, Finset.mem_filter, Finset.mem_compl] at h2
          have hs : G.src e' ∉ TV := hnot_TV_of_notS h2.2.1
          have hd : G.dst e' ∉ TV := hnot_TV_of_notS h2.2.2
          unfold CrossesCut at hcr'; tauto
        · exfalso
          have h3m := h3
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at h3m
          rcases h3m with heq' | heq'
          · rw [heq'] at hcr'
            exact hu1T ((hcut_cross_TV e₁ he1_cut).mp hcr')
          · rw [heq'] at hcr'
            exact hu2T ((hcut_cross_TV e₂ he2_cut).mp hcr')
      refine ⟨some ⟨e', he'_int⟩, fun h => he'_ne (congrArg Subtype.val (Option.some.inj h)), ?_⟩
      dsimp [CrossesCut, twoCutShoreGraph]
      rw [← hmem_TV, ← hmem_TV]
      exact hcr'

/-- **`2`-Edge-Cut Gluing Theorem**:
let `G` be a bridgeless loopless cubic multigraph and `cutEdges G S = {e₁, e₂}` (`e₁ ≠ e₂`) be a
`2`-edge cut of `G`. If both single-edge-closed shore multigraphs on `S` and `Sᶜ` admit
Berge–Fulkerson `6`-covers, then `G` admits a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_twoEdgeCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hbr : IsBridgeless G)
    {S : Finset V} {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut_eq : cutEdges G S = {e₁, e₂})
    (hcovS : HasBergeFulkersonCover
      (twoCutShoreGraph G S
        (cutShoreEndpoint G S e₁ (by rw [hcut_eq]; simp))
        (cutShoreEndpoint G S e₂ (by rw [hcut_eq]; simp))))
    (hcovSc : HasBergeFulkersonCover
      (twoCutShoreGraph G Sᶜ
        (cutShoreEndpoint G Sᶜ e₁ (by rw [cutEdges_compl_eq, hcut_eq]; simp))
        (cutShoreEndpoint G Sᶜ e₂ (by rw [cutEdges_compl_eq, hcut_eq]; simp)))) :
    HasBergeFulkersonCover G := by
  let he1S : e₁ ∈ cutEdges G S := by rw [hcut_eq]; simp
  let he2S : e₂ ∈ cutEdges G S := by rw [hcut_eq]; simp
  let he1Sc : e₁ ∈ cutEdges G Sᶜ := by rw [cutEdges_compl_eq]; exact he1S
  let he2Sc : e₂ ∈ cutEdges G Sᶜ := by rw [cutEdges_compl_eq]; exact he2S
  let u₁ := cutShoreEndpoint G S e₁ he1S
  let u₂ := cutShoreEndpoint G S e₂ he2S
  let w₁ := cutShoreEndpoint G Sᶜ e₁ he1Sc
  let w₂ := cutShoreEndpoint G Sᶜ e₂ he2Sc
  have hu12 : u₁ ≠ u₂ := twoCutEndpoints_ne_of_isBridgeless hcubic hbr hne hcut_eq
  have hcutSc_eq : cutEdges G Sᶜ = {e₁, e₂} := by rw [cutEdges_compl_eq, hcut_eq]
  have hw12 : w₁ ≠ w₂ := twoCutEndpoints_ne_of_isBridgeless hcubic hbr hne hcutSc_eq
  rcases hcovS with ⟨MS, hMS_one, hMS_cov⟩
  rcases hcovSc with ⟨MSc0, hMSc0_one, hMSc0_cov⟩
  let P : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => none ∈ MS i)
  let Q : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => none ∈ MSc0 i)
  obtain ⟨σ, hσ⟩ := exists_perm_aligning_pair P Q (hMS_cov none) (hMSc0_cov none)
  let MSc := fun i : Fin 6 => MSc0 (σ.symm i)
  have hMSc_perm := permuteBergeFulkersonCover hMSc0_one hMSc0_cov σ.symm
  have hMSc_one := hMSc_perm.1
  have hMSc_cov := hMSc_perm.2
  have hnone_iff : ∀ i : Fin 6, none ∈ MS i ↔ none ∈ MSc i := by
    intro i
    have h := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    simp only [P, Q, MSc, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact h.symm
  let intPartS : Fin 6 → Finset E := fun i =>
    Finset.univ.filter (fun e : E =>
      ∃ h : e ∈ internalEdges G S, (some ⟨e, h⟩ : Option {x // x ∈ internalEdges G S}) ∈ MS i)
  let intPartSc : Fin 6 → Finset E := fun i =>
    Finset.univ.filter (fun e : E =>
      ∃ h : e ∈ internalEdges G Sᶜ, (some ⟨e, h⟩ : Option {x // x ∈ internalEdges G Sᶜ}) ∈ MSc i)
  let M : Fin 6 → Finset E := fun i =>
    intPartS i ∪ intPartSc i ∪ (if none ∈ MS i then ({e₁, e₂} : Finset E) else ∅)
  refine ⟨M, ?_, ?_⟩
  · intro i v
    by_cases hvS : v ∈ S
    · -- Bijection between `incidentEdges G v ∩ M i` and `incidentEdges (twoCutShoreGraph G S u₁ u₂) ⟨v, hvS⟩ ∩ MS i`
      have hcard_eq :
          (incidentEdges G v ∩ M i).card =
            (incidentEdges (twoCutShoreGraph G S u₁ u₂) ⟨v, hvS⟩ ∩ MS i).card := by
        refine Finset.card_bij
          (fun e he =>
            if hint : e ∈ internalEdges G S then some ⟨e, hint⟩ else none) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_inter.mp he with ⟨hinc, heM⟩
          split_ifs with hint
          · simp only [M, intPartS, intPartSc, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and] at heM
            have hsome : (some ⟨e, hint⟩ : Option _) ∈ MS i := by
              rcases heM with (⟨_, hm⟩ | ⟨hsc, _⟩) | hcut_if
              · exact hm
              · exfalso
                rcases edge_trichotomy_of_cut G S e with ⟨_, hno, _⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
                · exact hno hsc
                · exact hno hint
                · exact hno hint
              · exfalso
                by_cases hn : none ∈ MS i
                · simp only [hn, ↓reduceIte] at hcut_if
                  have hec : e ∈ cutEdges G S := by rw [hcut_eq]; exact hcut_if
                  rcases edge_trichotomy_of_cut G S e with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
                  · exact hno hec
                  · exact hno hint
                  · exact hno hint
                · simp only [hn, ↓reduceIte] at hcut_if; exact Finset.notMem_empty e hcut_if
            refine Finset.mem_inter.mpr ⟨?_, hsome⟩
            rw [incidentEdges, Finset.mem_filter] at hinc ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [twoCutShoreGraph, Subtype.ext_iff] using hinc.2
          · -- `e ∉ internalEdges G S` and `e` is incident to `v ∈ S`, so `e ∈ cutEdges G S = {e₁, e₂}`!
            have he_cut : e ∈ cutEdges G S := by
              rw [incidentEdges, Finset.mem_filter] at hinc
              rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hint
              rcases hinc.2 with h1 | h2
              · exact Or.inr ⟨fun hs => hint ⟨hs, h1 ▸ hvS⟩, h1 ▸ hvS⟩
              · exact Or.inl ⟨h2 ▸ hvS, fun hd => hint ⟨h2 ▸ hvS, hd⟩⟩
            have hnone_mem : none ∈ MS i := by
              by_contra hno
              simp only [M, intPartS, intPartSc, hno, ↓reduceIte, Finset.union_empty,
                Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at heM
              rcases heM with ⟨hs, _⟩ | ⟨hsc, _⟩
              · exact hint hs
              · rcases edge_trichotomy_of_cut G S e with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, h3, _⟩
                · exact h1 he_cut
                · exact h2 he_cut
                · exact h3 hsc
            have hv_end : (⟨v, hvS⟩ : {x // x ∈ S}) = cutShoreEndpoint G S e he_cut :=
              eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hvS⟩ he_cut hinc
            refine Finset.mem_inter.mpr ⟨?_, hnone_mem⟩
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff]
            have hmem2 := he_cut
            rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hmem2
            rcases hmem2 with rfl | rfl
            · exact Or.inr hv_end.symm
            · exact Or.inl hv_end.symm
        · intro a₁ ha₁ a₂ ha₂ heq
          rcases Finset.mem_inter.mp ha₁ with ⟨hinc1, _⟩
          rcases Finset.mem_inter.mp ha₂ with ⟨hinc2, _⟩
          split_ifs at heq with h1 h2 h2
          · exact congrArg Subtype.val (Option.some.inj heq)
          · -- Both `a₁, a₂ ∉ internalEdges G S` and both incident to `v ∈ S`, so both in `cutEdges G S` with shore endpoint `⟨v, hvS⟩`!
            have hc1 : a₁ ∈ cutEdges G S := by
              rw [incidentEdges, Finset.mem_filter] at hinc1; rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              rcases hinc1.2 with hp | hq
              · exact Or.inr ⟨fun hs => h1 ⟨hs, hp ▸ hvS⟩, hp ▸ hvS⟩
              · exact Or.inl ⟨hq ▸ hvS, fun hd => h1 ⟨hq ▸ hvS, hd⟩⟩
            have hc2 : a₂ ∈ cutEdges G S := by
              rw [incidentEdges, Finset.mem_filter] at hinc2; rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              rcases hinc2.2 with hp | hq
              · exact Or.inr ⟨fun hs => h2 ⟨hs, hp ▸ hvS⟩, hp ▸ hvS⟩
              · exact Or.inl ⟨hq ▸ hvS, fun hd => h2 ⟨hq ▸ hvS, hd⟩⟩
            have he1 := (eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hvS⟩ hc1 hinc1).symm
            have he2 := (eq_cutShoreEndpoint_of_mem_incidentEdges G S ⟨v, hvS⟩ hc2 hinc2).symm
            rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
            rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
            · rfl
            · exact False.elim (hu12 (he1.trans he2.symm))
            · exact False.elim (hu12 (he2.trans he1.symm))
            · rfl
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hincY, hyM⟩
          cases y with
          | some a =>
            refine ⟨a.1, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [a.2]⟩
            · rw [incidentEdges, Finset.mem_filter] at hincY ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simpa only [twoCutShoreGraph, Subtype.ext_iff] using hincY.2
            · simp only [M, intPartS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact Or.inl (Or.inl ⟨a.2, hyM⟩)
          | none =>
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff] at hincY
            rcases hincY with hu2_eq | hu1_eq
            · have he2_not_int : e₂ ∉ internalEdges G S := by
                rcases edge_trichotomy_of_cut G S e₂ with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
                · exact False.elim (h he2S)
                · exact h
                · exact h
              refine ⟨e₂, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [he2_not_int]⟩
              · have h := cutShoreEndpoint_mem_incidentEdges G S e₂ he2S
                change e₂ ∈ incidentEdges G u₂.1 at h
                simpa [hu2_eq] using h
              · simp [M, hyM]
            · have he1_not_int : e₁ ∉ internalEdges G S := by
                rcases edge_trichotomy_of_cut G S e₁ with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
                · exact False.elim (h he1S)
                · exact h
                · exact h
              refine ⟨e₁, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [he1_not_int]⟩
              · have h := cutShoreEndpoint_mem_incidentEdges G S e₁ he1S
                change e₁ ∈ incidentEdges G u₁.1 at h
                simpa [hu1_eq] using h
              · simp [M, hyM]
      rw [hcard_eq, hMS_one i ⟨v, hvS⟩]
    · -- Symmetric `v ∈ Sᶜ` case!
      have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
      have hcard_eq :
          (incidentEdges G v ∩ M i).card =
            (incidentEdges (twoCutShoreGraph G Sᶜ w₁ w₂) ⟨v, hvSc⟩ ∩ MSc i).card := by
        refine Finset.card_bij
          (fun e he =>
            if hint : e ∈ internalEdges G Sᶜ then some ⟨e, hint⟩ else none) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_inter.mp he with ⟨hinc, heM⟩
          split_ifs with hint
          · simp only [M, intPartS, intPartSc, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and] at heM
            have hsome : (some ⟨e, hint⟩ : Option _) ∈ MSc i := by
              rcases heM with (⟨hs, _⟩ | ⟨_, hm⟩) | hcut_if
              · exfalso
                rcases edge_trichotomy_of_cut G S e with ⟨_, hno, _⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
                · exact hno hint
                · exact hno hs
                · exact hno hs
              · exact hm
              · exfalso
                by_cases hn : none ∈ MS i
                · simp only [hn, ↓reduceIte] at hcut_if
                  have hec : e ∈ cutEdges G S := by rw [hcut_eq]; exact hcut_if
                  rcases edge_trichotomy_of_cut G S e with ⟨_, _, hno⟩ | ⟨_, _, hno⟩ | ⟨_, hno, _⟩
                  · exact hno hec
                  · exact hno hec
                  · exact hno hint
                · simp only [hn, ↓reduceIte] at hcut_if; exact Finset.notMem_empty e hcut_if
            refine Finset.mem_inter.mpr ⟨?_, hsome⟩
            rw [incidentEdges, Finset.mem_filter] at hinc ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [twoCutShoreGraph, Subtype.ext_iff] using hinc.2
          · have he_cutSc : e ∈ cutEdges G Sᶜ := by
              rw [incidentEdges, Finset.mem_filter] at hinc
              rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hint
              rcases hinc.2 with h1 | h2
              · exact Or.inr ⟨fun hs => hint ⟨hs, h1 ▸ hvSc⟩, h1 ▸ hvSc⟩
              · exact Or.inl ⟨h2 ▸ hvSc, fun hd => hint ⟨h2 ▸ hvSc, hd⟩⟩
            have he_cut : e ∈ cutEdges G S := by rw [← cutEdges_compl_eq]; exact he_cutSc
            have hnone_mem : none ∈ MSc i := by
              rw [← hnone_iff i]
              by_contra hno
              simp only [M, intPartS, intPartSc, hno, ↓reduceIte, Finset.union_empty,
                Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at heM
              rcases heM with ⟨hs, _⟩ | ⟨hsc, _⟩
              · rcases edge_trichotomy_of_cut G S e with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨h3, _, _⟩
                · exact h1 he_cut
                · exact h2 he_cut
                · exact h3 hs
              · exact hint hsc
            have hv_end : (⟨v, hvSc⟩ : {x // x ∈ Sᶜ}) = cutShoreEndpoint G Sᶜ e he_cutSc :=
              eq_cutShoreEndpoint_of_mem_incidentEdges G Sᶜ ⟨v, hvSc⟩ he_cutSc hinc
            refine Finset.mem_inter.mpr ⟨?_, hnone_mem⟩
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff]
            have hmem2 := he_cutSc
            rw [hcutSc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem2
            rcases hmem2 with rfl | rfl
            · exact Or.inr hv_end.symm
            · exact Or.inl hv_end.symm
        · intro a₁ ha₁ a₂ ha₂ heq
          rcases Finset.mem_inter.mp ha₁ with ⟨hinc1, _⟩
          rcases Finset.mem_inter.mp ha₂ with ⟨hinc2, _⟩
          split_ifs at heq with h1 h2 h2
          · exact congrArg Subtype.val (Option.some.inj heq)
          · have hc1 : a₁ ∈ cutEdges G Sᶜ := by
              rw [incidentEdges, Finset.mem_filter] at hinc1; rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              rcases hinc1.2 with hp | hq
              · exact Or.inr ⟨fun hs => h1 ⟨hs, hp ▸ hvSc⟩, hp ▸ hvSc⟩
              · exact Or.inl ⟨hq ▸ hvSc, fun hd => h1 ⟨hq ▸ hvSc, hd⟩⟩
            have hc2 : a₂ ∈ cutEdges G Sᶜ := by
              rw [incidentEdges, Finset.mem_filter] at hinc2; rw [mem_cutEdges_iff]
              simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              rcases hinc2.2 with hp | hq
              · exact Or.inr ⟨fun hs => h2 ⟨hs, hp ▸ hvSc⟩, hp ▸ hvSc⟩
              · exact Or.inl ⟨hq ▸ hvSc, fun hd => h2 ⟨hq ▸ hvSc, hd⟩⟩
            have he1 := (eq_cutShoreEndpoint_of_mem_incidentEdges G Sᶜ ⟨v, hvSc⟩ hc1 hinc1).symm
            have he2 := (eq_cutShoreEndpoint_of_mem_incidentEdges G Sᶜ ⟨v, hvSc⟩ hc2 hinc2).symm
            rw [hcutSc_eq, Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
            rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
            · rfl
            · exact False.elim (hw12 (he1.trans he2.symm))
            · exact False.elim (hw12 (he2.trans he1.symm))
            · rfl
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hincY, hyM⟩
          cases y with
          | some b =>
            refine ⟨b.1, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [b.2]⟩
            · rw [incidentEdges, Finset.mem_filter] at hincY ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simpa only [twoCutShoreGraph, Subtype.ext_iff] using hincY.2
            · simp only [M, intPartSc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact Or.inl (Or.inr ⟨b.2, hyM⟩)
          | none =>
            have hyMS : none ∈ MS i := (hnone_iff i).mpr hyM
            rw [none_mem_incidentEdges_twoCutShoreGraph_iff] at hincY
            rcases hincY with hw2_eq | hw1_eq
            · have he2_not_int : e₂ ∉ internalEdges G Sᶜ := by
                rcases edge_trichotomy_of_cut G S e₂ with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
                · exact h
                · exact False.elim (h he2S)
                · exact h
              refine ⟨e₂, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [he2_not_int]⟩
              · have h := cutShoreEndpoint_mem_incidentEdges G Sᶜ e₂ he2Sc
                change e₂ ∈ incidentEdges G w₂.1 at h
                simpa [hw2_eq] using h
              · simp [M, hyMS]
            · have he1_not_int : e₁ ∉ internalEdges G Sᶜ := by
                rcases edge_trichotomy_of_cut G S e₁ with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
                · exact h
                · exact False.elim (h he1S)
                · exact h
              refine ⟨e₁, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [he1_not_int]⟩
              · have h := cutShoreEndpoint_mem_incidentEdges G Sᶜ e₁ he1Sc
                change e₁ ∈ incidentEdges G w₁.1 at h
                simpa [hw1_eq] using h
              · simp [M, hyMS]
      rw [hcard_eq, hMSc_one i ⟨v, hvSc⟩]
  · intro e
    rcases edge_trichotomy_of_cut G S e with ⟨heS, heSc, heCut⟩ | ⟨heS, heSc, heCut⟩ | ⟨heS, heSc, heCut⟩
    · have hiff : ∀ i : Fin 6, e ∈ M i ↔ (some ⟨e, heS⟩ : Option _) ∈ MS i := by
        intro i
        simp only [M, intPartS, intPartSc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ((⟨_, hm⟩ | ⟨hsc, _⟩) | hcut_if)
          · exact hm
          · exact False.elim (heSc hsc)
          · by_cases hn : none ∈ MS i
            · simp only [hn, ↓reduceIte] at hcut_if
              exact False.elim (heCut (by rw [hcut_eq]; exact hcut_if))
            · simp only [hn, ↓reduceIte] at hcut_if
              exact False.elim (Finset.notMem_empty e hcut_if)
        · intro hm; exact Or.inl (Or.inl ⟨heS, hm⟩)
      simpa [hiff] using hMS_cov (some ⟨e, heS⟩)
    · have hiff : ∀ i : Fin 6, e ∈ M i ↔ (some ⟨e, heSc⟩ : Option _) ∈ MSc i := by
        intro i
        simp only [M, intPartS, intPartSc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ((⟨hs, _⟩ | ⟨_, hm⟩) | hcut_if)
          · exact False.elim (heS hs)
          · exact hm
          · by_cases hn : none ∈ MS i
            · simp only [hn, ↓reduceIte] at hcut_if
              exact False.elim (heCut (by rw [hcut_eq]; exact hcut_if))
            · simp only [hn, ↓reduceIte] at hcut_if
              exact False.elim (Finset.notMem_empty e hcut_if)
        · intro hm; exact Or.inl (Or.inr ⟨heSc, hm⟩)
      simpa [hiff] using hMSc_cov (some ⟨e, heSc⟩)
    · have he12 : e ∈ ({e₁, e₂} : Finset E) := by rw [← hcut_eq]; exact heCut
      have hiff : ∀ i : Fin 6, e ∈ M i ↔ none ∈ MS i := by
        intro i
        simp only [M, intPartS, intPartSc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ((⟨hs, _⟩ | ⟨hsc, _⟩) | hcut_if)
          · exact False.elim (heS hs)
          · exact False.elim (heSc hsc)
          · by_cases hn : none ∈ MS i
            · exact hn
            · simp only [hn, ↓reduceIte] at hcut_if
              exact False.elim (Finset.notMem_empty e hcut_if)
        · intro hn
          simp only [hn, ↓reduceIte]
          exact Or.inr he12
      simpa [hiff] using hMS_cov none

end TruthMines.BergeFulkersonConjecture
