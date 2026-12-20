import TruthMines.BergeFulkersonConjecture.Stage2TwoBridge

/-!
# Stage-1 Quarter-Vector Extension (`𝒱(G) ≠ ∅ ⟹ ℱℛ(G) ≠ ∅`)

Proves that every `4`-edge-connected `1`-factor pair `(M₀, M₁)` (`IsFourECPair G M₀ M₁`, i.e.,
`(M₀, M₁) ∈ 𝒱(G)`) on a finite loopless cubic multigraph `G` extends unconditionally to a
Fan–Raspaud triple `(M₀, M₁, M₂)` (`IsFanRaspaudTriple G M₀ M₁ M₂`, `M₀ ∩ M₁ ∩ M₂ = ∅`).

Geometrically, `w_ℋ = (1/4) · 1_{E(ℋ(M₀, M₁))}` has weighted degree `4 · (1/4) = 1` at every
vertex and weighted cut capacity `≥ 4 · (1/4) = 1` across every proper nonempty cut, so Tutte's
`1`-Factor Theorem (`SimpleGraph.tutte`) on `supp(ℋ(M₀, M₁)) = E \ (M₀ ∩ M₁)` yields a `1`-factor
`M₂` avoiding `M₀ ∩ M₁` (with `+8` weighted Tutte-barrier surplus `4 · (|U| + 2) > 4 · |U|`).
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-- Support of the `4`-regular pair-complement `ℋ(M₀, M₁) = 2E(G) - M₀ - M₁`. -/
def pairSupportEdges {E : Type} [Fintype E] [DecidableEq E]
    (M₀ M₁ : Finset E) : Finset E :=
  Finset.univ.filter (fun e => 0 < pairComplementMult M₀ M₁ e)

lemma mem_pairSupportEdges_iff_not_both
    {E : Type} [Fintype E] [DecidableEq E] (M₀ M₁ : Finset E) (e : E) :
    e ∈ pairSupportEdges M₀ M₁ ↔ ¬ (e ∈ M₀ ∧ e ∈ M₁) := by
  unfold pairSupportEdges pairComplementMult
  rw [Finset.mem_filter]
  by_cases h0 : e ∈ M₀ <;> by_cases h1 : e ∈ M₁ <;> simp [h0, h1]

lemma pairComplementMult_add_indicators_eq_two
    {E : Type} [DecidableEq E] (M₀ M₁ : Finset E) (e : E) :
    pairComplementMult M₀ M₁ e +
      ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0)) = 2 := by
  unfold pairComplementMult
  by_cases h0 : e ∈ M₀ <;> by_cases h1 : e ∈ M₁ <;> simp [h0, h1]

/-- Every vertex `v` of a loopless cubic multigraph has exact weighted degree `4` in
`ℋ(M₀, M₁)` for any two `1`-factors `M₀, M₁`. -/
theorem sum_pairComplementMult_incidentEdges_eq_four
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ : Finset E} (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁) (v : V) :
    ∑ e ∈ incidentEdges G v, pairComplementMult M₀ M₁ e = 4 := by
  have hsum_two :
      ∑ e ∈ incidentEdges G v,
        (pairComplementMult M₀ M₁ e +
          ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0))) =
      2 * (incidentEdges G v).card := by
    have hcongr :
        ∀ e ∈ incidentEdges G v,
          pairComplementMult M₀ M₁ e +
            ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0)) = 2 :=
      fun e _ => pairComplementMult_add_indicators_eq_two M₀ M₁ e
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hind : ∀ (M : Finset E),
      ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) = (incidentEdges G v ∩ M).card := by
    intro M
    rw [← Finset.sum_filter]
    have hf : (incidentEdges G v).filter (fun e => e ∈ M) = incidentEdges G v ∩ M := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    hind M₀, hind M₁, h0 v, h1 v,
    card_incidentEdges_of_isLooplessCubic hcubic v] at hsum_two
  omega

/-- **Stage-1 Quarter-Vector Extension Theorem (`𝒱(G) ≠ ∅ ⟹ ℱℛ(G) ≠ ∅`)**:
for every finite loopless cubic multigraph `G` and every `4`-edge-connected `1`-factor pair
`(M₀, M₁)` (`IsFourECPair G M₀ M₁`), there exists a `1`-factor `M₂` of `G` disjoint from
`M₀ ∩ M₁` (`M₂ ⊆ pairSupportEdges M₀ M₁`), forming a Fan–Raspaud triple
`IsFanRaspaudTriple G M₀ M₁ M₂`. -/
theorem exists_isFanRaspaudTriple_of_isFourECPair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ : Finset E} (h4ec : IsFourECPair G M₀ M₁) :
    ∃ M₂ : Finset E, M₂ ⊆ pairSupportEdges M₀ M₁ ∧ IsFanRaspaudTriple G M₀ M₁ M₂ := by
  classical
  rcases h4ec with ⟨h0, h1, hcut4⟩
  let F₂ : Finset E := pairSupportEdges M₀ M₁
  let SG₂ : SimpleGraph V := subSimpleGraph G hcubic.1 F₂
  have hno_viol : ∀ u : Set V, ¬ SG₂.IsTutteViolator u := by
    intro u hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let SubU : SG₂.Subgraph := (⊤ : SG₂.Subgraph).deleteVerts u
    let H := SubU.coe
    have hSubU_verts : ∀ x : V, x ∈ SubU.verts ↔ x ∉ u := fun x => by simp [SubU]
    let U : Finset V := u.toFinset
    have hu_ncard : u.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let OddC : Finset H.ConnectedComponent := H.oddComponents.toFinset
    have hodd_ncard : H.oddComponents.ncard = OddC.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hevenV : Even (Fintype.card V) :=
      even_fintype_card_of_isOneFactor hcubic.1 h0
    let compVerts : H.ConnectedComponent → Finset V :=
      fun K => K.supp.toFinset.image Subtype.val
    have hcomp_card : ∀ K : H.ConnectedComponent, (compVerts K).card = K.supp.ncard := by
      intro K
      dsimp [compVerts]
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
    have hcomp_notMem_u : ∀ (K : H.ConnectedComponent) {x : V}, x ∈ compVerts K → x ∉ u := by
      intro K x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (hSubU_verts a.1).mp a.2
    have hdisj_compVerts :
        ∀ K₁ ∈ (Finset.univ : Finset H.ConnectedComponent),
        ∀ K₂ ∈ (Finset.univ : Finset H.ConnectedComponent),
          K₁ ≠ K₂ → Disjoint (compVerts K₁) (compVerts K₂) := by
      intro K₁ _ K₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a₁, ha1, hxa1⟩
      rcases Finset.mem_image.mp hx2 with ⟨a₂, ha2, hxa2⟩
      have ha_eq : a₁ = a₂ := Subtype.ext (hxa1.trans hxa2.symm)
      rw [Set.mem_toFinset] at ha1 ha2
      rw [ha_eq] at ha1
      exact Set.disjoint_left.mp
        (SimpleGraph.pairwise_disjoint_supp_connectedComponent H hne) ha1 ha2
    have hpartV :
        U ∪ (Finset.univ : Finset H.ConnectedComponent).biUnion compVerts = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hxu : x ∈ u
      · exact Or.inl (Set.mem_toFinset.mpr hxu)
      · refine Or.inr ?_
        let ax : SubU.verts := ⟨x, (hSubU_verts x).mpr hxu⟩
        refine ⟨H.connectedComponentMk ax, Finset.mem_image.mpr ⟨ax, ?_, rfl⟩⟩
        rw [Set.mem_toFinset]; simp
    have hdisj_U_comps :
        Disjoint U ((Finset.univ : Finset H.ConnectedComponent).biUnion compVerts) := by
      rw [Finset.disjoint_left]
      intro x hxU hxB
      rcases Finset.mem_biUnion.mp hxB with ⟨K, _, hxK⟩
      exact hcomp_notMem_u K hxK (Set.mem_toFinset.mp hxU)
    have hV_eq :
        Fintype.card V = U.card + ∑ K : H.ConnectedComponent, (compVerts K).card := by
      rw [← Finset.card_univ, ← hpartV, Finset.card_union_of_disjoint hdisj_U_comps,
        Finset.card_biUnion hdisj_compVerts]
    have hparity_U_OddC : Even (U.card + OddC.card) := by
      let EvenC : Finset H.ConnectedComponent := Finset.univ.filter (fun K => K ∉ OddC)
      have hsplit :
          (∑ K : H.ConnectedComponent, (compVerts K).card) =
            (∑ K ∈ OddC, (compVerts K).card) + (∑ K ∈ EvenC, (compVerts K).card) := by
        have hunion : OddC ∪ EvenC = Finset.univ := by
          ext K; by_cases hK : K ∈ OddC <;> simp [EvenC, hK]
        have hdisjOE : Disjoint OddC EvenC := by
          rw [Finset.disjoint_left]; intro K h1 h2; exact (Finset.mem_filter.mp h2).2 h1
        rw [← Finset.sum_union hdisjOE, hunion]
      have hdvd_evenSum : 2 ∣ ∑ K ∈ EvenC, (compVerts K).card := by
        refine Finset.dvd_sum fun K hK => ?_
        have hnotOdd : ¬ Odd K.supp.ncard := by
          intro ho
          exact (Finset.mem_filter.mp hK).2 (Set.mem_toFinset.mpr ho)
        rw [hcomp_card K]
        rcases Nat.not_odd_iff_even.mp hnotOdd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hdvd_oddDiff : 2 ∣ ((∑ K ∈ OddC, (compVerts K).card) + OddC.card) := by
        have h1' : OddC.card = ∑ _K ∈ OddC, 1 := by simp
        rw [h1', ← Finset.sum_add_distrib]
        refine Finset.dvd_sum fun K hK => ?_
        have hmK : K ∈ H.oddComponents := Set.mem_toFinset.mp hK
        have ho : Odd (compVerts K).card := by
          rw [hcomp_card K]; exact hmK
        rcases ho with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      rcases hevenV with ⟨mV, hmV⟩
      rcases hdvd_evenSum with ⟨mE, hmE⟩
      rcases hdvd_oddDiff with ⟨mO, hmO⟩
      refine ⟨mV + mO - mE - ∑ K ∈ OddC, (compVerts K).card, ?_⟩
      omega
    have hge_plus_two : U.card + 2 ≤ OddC.card := by
      rw [hu_ncard, hodd_ncard] at hviol
      rcases hparity_U_OddC with ⟨m, hm⟩
      omega
    have hcut_endpoints :
        ∀ (K : H.ConnectedComponent) {e : E}, e ∈ cutEdges G (compVerts K) ∩ F₂ →
          (G.src e ∈ compVerts K ∧ G.dst e ∈ U) ∨ (G.dst e ∈ compVerts K ∧ G.src e ∈ U) := by
      intro K e he
      rcases Finset.mem_inter.mp he with ⟨he_cut, he_F⟩
      rcases (mem_cutEdges_iff G (compVerts K) e).mp he_cut with ⟨hsK, hd_notK⟩ | ⟨hs_notK, hdK⟩
      · refine Or.inl ⟨hsK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hd_not_u
        rcases Finset.mem_image.mp hsK with ⟨a, ha_supp, hsa⟩
        rw [Set.mem_toFinset] at ha_supp
        let b : SubU.verts := ⟨G.dst e, (hSubU_verts (G.dst e)).mpr hd_not_u⟩
        have hadjH : H.Adj a b := by
          simp only [H, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨(hSubU_verts a.1).mp a.2, hd_not_u, ⟨e, he_F, Or.inl ⟨hsa.symm, rfl⟩⟩⟩
        have hb_supp : b ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha_supp ⊢
          rw [← ha_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.symm.reachable
        exact hd_notK (Finset.mem_image.mpr ⟨b, Set.mem_toFinset.mpr hb_supp, rfl⟩)
      · refine Or.inr ⟨hdK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hs_not_u
        rcases Finset.mem_image.mp hdK with ⟨b, hb_supp, hdb⟩
        rw [Set.mem_toFinset] at hb_supp
        let a : SubU.verts := ⟨G.src e, (hSubU_verts (G.src e)).mpr hs_not_u⟩
        have hadjH : H.Adj a b := by
          simp only [H, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨hs_not_u, (hSubU_verts b.1).mp b.2, ⟨e, he_F, Or.inl ⟨rfl, hdb.symm⟩⟩⟩
        have ha_supp : a ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb_supp ⊢
          rw [← hb_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
        exact hs_notK (Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr ha_supp, rfl⟩)
    let W : H.ConnectedComponent → Finset E := fun K => cutEdges G (compVerts K) ∩ F₂
    have hdisj_W :
        ∀ K₁ ∈ OddC, ∀ K₂ ∈ OddC, K₁ ≠ K₂ → Disjoint (W K₁) (W K₂) := by
      intro K₁ _ K₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hep1 := hcut_endpoints K₁ he1
      have hep2 := hcut_endpoints K₂ he2
      have hcommon : ∃ x : V, x ∈ compVerts K₁ ∧ x ∈ compVerts K₂ := by
        rcases hep1 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;> rcases hep2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
        · exact ⟨G.src e, hs1, hs2⟩
        · exact False.elim ((hcomp_notMem_u K₂ hd2) (Set.mem_toFinset.mp hd1))
        · exact False.elim ((hcomp_notMem_u K₁ hd1) (Set.mem_toFinset.mp hd2))
        · exact ⟨G.dst e, hd1, hd2⟩
      rcases hcommon with ⟨x, hx1, hx2⟩
      exact Finset.disjoint_left.mp
        (hdisj_compVerts K₁ (Finset.mem_univ _) K₂ (Finset.mem_univ _) hne) hx1 hx2
    have hsub_incU : OddC.biUnion W ⊆ U.biUnion (incidentEdges G) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨K, _, heK⟩
      rcases hcut_endpoints K heK with ⟨_, hdU⟩ | ⟨_, hsU⟩
      · exact Finset.mem_biUnion.mpr
          ⟨G.dst e, hdU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨G.src e, hsU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    let wSum : H.ConnectedComponent → ℕ :=
      fun K => ∑ e ∈ W K, pairComplementMult M₀ M₁ e
    have hwSum_eq_cut :
        ∀ K : H.ConnectedComponent,
          wSum K = ∑ e ∈ cutEdges G (compVerts K), pairComplementMult M₀ M₁ e := by
      intro K
      dsimp [wSum, W, F₂]
      have hf :
          cutEdges G (compVerts K) ∩ pairSupportEdges M₀ M₁ =
            (cutEdges G (compVerts K)).filter (fun e => pairComplementMult M₀ M₁ e ≠ 0) := by
        ext e
        simp only [Finset.mem_inter, pairSupportEdges, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.pos_iff_ne_zero]
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hz : pairComplementMult M₀ M₁ e = 0 <;> simp [hz]
    have hOdd_ge4 : ∀ K ∈ OddC, 4 ≤ wSum K := by
      intro K hK
      have hmK : K ∈ H.oddComponents := Set.mem_toFinset.mp hK
      have ho : Odd (compVerts K).card := by
        rw [hcomp_card K]; exact hmK
      have hK_ne : (compVerts K).Nonempty := by
        rcases ho with ⟨m, hm⟩
        exact Finset.card_pos.mp (by omega)
      have hK_ne_univ : compVerts K ≠ Finset.univ := by
        intro huniv
        have hoddV : Odd (Fintype.card V) := by
          rw [← Finset.card_univ, ← huniv]; exact ho
        exact (Nat.not_odd_iff_even.mpr hevenV) hoddV
      rw [hwSum_eq_cut K]
      exact hcut4 (compVerts K) hK_ne hK_ne_univ
    have hlow_bound : 4 * OddC.card ≤ ∑ K ∈ OddC, wSum K := by
      have := Finset.card_nsmul_le_sum OddC wSum 4 hOdd_ge4
      simpa [smul_eq_mul, mul_comm] using this
    have hlow_sum :
        ∑ K ∈ OddC, wSum K = ∑ e ∈ OddC.biUnion W, pairComplementMult M₀ M₁ e := by
      rw [Finset.sum_biUnion hdisj_W]
    have hmid_sum :
        ∑ e ∈ OddC.biUnion W, pairComplementMult M₀ M₁ e ≤
          ∑ e ∈ U.biUnion (incidentEdges G), pairComplementMult M₀ M₁ e :=
      Finset.sum_le_sum_of_subset hsub_incU
    have hbiUnion_le :
        ∀ (S : Finset V),
          ∑ e ∈ S.biUnion (incidentEdges G), pairComplementMult M₀ M₁ e ≤
            ∑ v ∈ S, ∑ e ∈ incidentEdges G v, pairComplementMult M₀ M₁ e := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion_le :
            ∑ e ∈ incidentEdges G a ∪ s.biUnion (incidentEdges G),
                pairComplementMult M₀ M₁ e ≤
              (∑ e ∈ incidentEdges G a, pairComplementMult M₀ M₁ e) +
              (∑ e ∈ s.biUnion (incidentEdges G), pairComplementMult M₀ M₁ e) := by
          have hinter :=
            Finset.sum_union_inter (s₁ := incidentEdges G a) (s₂ := s.biUnion (incidentEdges G))
              (f := pairComplementMult M₀ M₁)
          omega
        exact hunion_le.trans (Nat.add_le_add_left ih _)
    have hhigh_sum :
        ∑ e ∈ U.biUnion (incidentEdges G), pairComplementMult M₀ M₁ e ≤ 4 * U.card := by
      refine (hbiUnion_le U).trans ?_
      have hc : ∀ v ∈ U, ∑ e ∈ incidentEdges G v, pairComplementMult M₀ M₁ e = 4 :=
        fun v _ => sum_pairComplementMult_incidentEdges_eq_four hcubic h0 h1 v
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Lift the perfect matching of `SG₂` to a `1`-factor `M₂ ⊆ F₂` of `G`
  obtain ⟨M, hM⟩ := SG₂.tutte.mpr hno_viol
  have hM_uniq : ∀ v : V, ∃! w : V, M.Adj v w :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate : V → V := fun v => Classical.choose (hM_uniq v)
  have hmate_adj : ∀ v : V, M.Adj v (mate v) := fun v => (Classical.choose_spec (hM_uniq v)).1
  have hmate_uniq : ∀ (v w : V), M.Adj v w → w = mate v :=
    fun v w h => (Classical.choose_spec (hM_uniq v)).2 w h
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v =>
    (hmate_uniq (mate v) v (hmate_adj v).symm).symm
  let pairs : Finset (Sym2 V) := Finset.univ.image (fun v : V => s(v, mate v))
  have hex_edge : ∀ p : {q : Sym2 V // q ∈ pairs}, ∃ e ∈ F₂, s(G.src e, G.dst e) = p.1 := by
    intro p
    rcases Finset.mem_image.mp p.2 with ⟨v, _, hp_eq⟩
    have hadjSG : SG₂.Adj v (mate v) := M.adj_sub (hmate_adj v)
    rcases hadjSG with ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2]⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2, Sym2.eq_swap]⟩
  let pickEdge : {q : Sym2 V // q ∈ pairs} → E := fun p => Classical.choose (hex_edge p)
  have hpick_mem : ∀ p : {q : Sym2 V // q ∈ pairs}, pickEdge p ∈ F₂ :=
    fun p => (Classical.choose_spec (hex_edge p)).1
  have hpick_spec : ∀ p : {q : Sym2 V // q ∈ pairs},
      s(G.src (pickEdge p), G.dst (pickEdge p)) = p.1 :=
    fun p => (Classical.choose_spec (hex_edge p)).2
  let M₂ : Finset E := Finset.univ.image pickEdge
  have hM2_sub : M₂ ⊆ F₂ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact hpick_mem p
  have hM2_one : IsOneFactor G M₂ := by
    intro v
    let pv : {q : Sym2 V // q ∈ pairs} :=
      ⟨s(v, mate v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
    have hsingle : incidentEdges G v ∩ M₂ = {pickEdge pv} := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hinc, heM⟩
        rcases Finset.mem_image.mp heM with ⟨q, _, rfl⟩
        have hv_in_q : v ∈ q.1 := by
          rw [← hpick_spec q, Sym2.mem_iff]
          rw [incidentEdges, Finset.mem_filter] at hinc
          rcases hinc.2 with h1 | h2
          · exact Or.inr h1.symm
          · exact Or.inl h2.symm
        rcases Finset.mem_image.mp q.2 with ⟨u, _, hqu⟩
        rw [← hqu, Sym2.mem_iff] at hv_in_q
        have hqp : q = pv := by
          apply Subtype.ext
          dsimp [pv]
          rw [← hqu]
          rcases hv_in_q with rfl | rfl
          · rfl
          · rw [hmate_inv u, Sym2.eq_swap]
        rw [hqp]
      · rintro rfl
        refine ⟨?_, Finset.mem_image.mpr ⟨pv, Finset.mem_univ pv, rfl⟩⟩
        rw [incidentEdges, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hv_mem : v ∈ s(G.src (pickEdge pv), G.dst (pickEdge pv)) := by
          rw [hpick_spec pv]; exact Sym2.mem_mk_left v (mate v)
        rcases Sym2.mem_iff.mp hv_mem with h1 | h2
        · exact Or.inr h1.symm
        · exact Or.inl h2.symm
    rw [hsingle, Finset.card_singleton]
  refine ⟨M₂, hM2_sub, h0, h1, hM2_one, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases Finset.mem_inter.mp he with ⟨he01, he2⟩
  rcases Finset.mem_inter.mp he01 with ⟨he0, he1⟩
  exact ((mem_pairSupportEdges_iff_not_both M₀ M₁ e).mp (hM2_sub he2)) ⟨he0, he1⟩

end TruthMines.BergeFulkersonConjecture
