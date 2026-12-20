import Mathlib.Combinatorics.SimpleGraph.Tutte
import TruthMines.BergeFulkersonConjecture.Defs

/-!
# Stage 2 Two-Bridge Extension Theorem (`ℱℛ(G) → 𝒬₄(G)` under `|Br(𝒢₃)| ≤ 2`)

Proves `exists_isFourPacking_of_isFanRaspaudTriple_of_card_tripleBridgeEdges_le_two`
(generalizing Petersen's 1891 theorem and its `2`-bridge extension to the `3`-regular
triple-complement multigraph `𝒢₃(M₀, M₁, M₂) = 2E(G) - (M₀ + M₁ + M₂)` of any Fan–Raspaud triple
`(M₀, M₁, M₂)`):
- Whenever `M₀ ∩ M₁ ∩ M₂ = ∅`, `𝒢₃(M₀, M₁, M₂)` has exact weighted degree `3` at every vertex and
  odd weighted cut capacity across every odd-sized vertex subset `S ⊆ V`.
- Every Tutte violator of `supp(𝒢₃)` therefore forces `OddC.card ≥ U.card + 2` odd components and
  at least `3` pairwise-disjoint bridge edges of `𝒢₃` incident to `U`.
- In particular, whenever `(tripleBridgeEdges G M₀ M₁ M₂).card ≤ 2`, `𝒢₃(M₀, M₁, M₂)` admits a
  `1`-factor `M₃` of `G`, yielding `IsFourPacking G ![M₀, M₁, M₂, M₃]`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-- Support edge set `supp(𝒢₃(M₀, M₁, M₂)) = {e ∈ E : tripleComplementMult M₀ M₁ M₂ e > 0}`. -/
def tripleSupportEdges {E : Type} [Fintype E] [DecidableEq E]
    (M₀ M₁ M₂ : Finset E) : Finset E :=
  Finset.univ.filter (fun e => 0 < tripleComplementMult M₀ M₁ M₂ e)

/-- Bridge edges of `𝒢₃(M₀, M₁, M₂)`: edges `e ∈ supp(𝒢₃)` that form the unique `𝒢₃`-edge crossing
some cut `(S, V \ S)` with total `𝒢₃`-cut weight `1`. -/
def tripleBridgeEdges {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ M₂ : Finset E) : Finset E :=
  (tripleSupportEdges M₀ M₁ M₂).filter (fun e =>
    ∃ S : Finset V,
      cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂ = {e} ∧
      ∑ f ∈ cutEdges G S, tripleComplementMult M₀ M₁ M₂ f = 1)

lemma tripleComplementMult_add_indicators_eq_two
    {E : Type} [DecidableEq E] {M₀ M₁ M₂ : Finset E}
    (hempty : M₀ ∩ M₁ ∩ M₂ = ∅) (e : E) :
    tripleComplementMult M₀ M₁ M₂ e +
      ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0)) = 2 := by
  have hnot : ¬ (e ∈ M₀ ∧ e ∈ M₁ ∧ e ∈ M₂) := by
    rintro ⟨h0, h1, h2⟩
    have hm : e ∈ M₀ ∩ M₁ ∩ M₂ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0, h1⟩, h2⟩
    rw [hempty] at hm
    exact Finset.notMem_empty e hm
  unfold tripleComplementMult
  by_cases h0 : e ∈ M₀ <;> by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp_all

/-- Every vertex `v` of a loopless cubic multigraph has exact weighted degree `3` in
`𝒢₃(M₀, M₁, M₂)` for any Fan–Raspaud triple `(M₀, M₁, M₂)`. -/
theorem sum_tripleComplementMult_incidentEdges_eq_three
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ M₂ : Finset E} (hFR : IsFanRaspaudTriple G M₀ M₁ M₂) (v : V) :
    ∑ e ∈ incidentEdges G v, tripleComplementMult M₀ M₁ M₂ e = 3 := by
  rcases hFR with ⟨h0, h1, h2, hempty⟩
  have hsum_two :
      ∑ e ∈ incidentEdges G v,
        (tripleComplementMult M₀ M₁ M₂ e +
          ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0))) =
      2 * (incidentEdges G v).card := by
    have hcongr :
        ∀ e ∈ incidentEdges G v,
          tripleComplementMult M₀ M₁ M₂ e +
            ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0)) = 2 :=
      fun e _ => tripleComplementMult_add_indicators_eq_two hempty e
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hind : ∀ (M : Finset E),
      ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) = (incidentEdges G v ∩ M).card := by
    intro M
    rw [← Finset.sum_filter]
    have hf : (incidentEdges G v).filter (fun e => e ∈ M) = incidentEdges G v ∩ M := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hind M₀, hind M₁, hind M₂, h0 v, h1 v, h2 v,
    card_incidentEdges_of_isLooplessCubic hcubic v] at hsum_two
  omega

/-- Exact cut-boundary identity for `𝒢₃(M₀, M₁, M₂)`:
`∑_{e ∈ ∂_G(S)} tripleComplementMult M₀ M₁ M₂ e + |∂S ∩ M₀| + |∂S ∩ M₁| + |∂S ∩ M₂| = 2|∂_G(S)|`. -/
theorem sum_tripleComplementMult_cutEdges_eq
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {M₀ M₁ M₂ : Finset E}
    (hempty : M₀ ∩ M₁ ∩ M₂ = ∅) (S : Finset V) :
    (∑ e ∈ cutEdges G S, tripleComplementMult M₀ M₁ M₂ e) +
      ((cutEdges G S ∩ M₀).card + (cutEdges G S ∩ M₁).card + (cutEdges G S ∩ M₂).card) =
      2 * (cutEdges G S).card := by
  have hind : ∀ (M : Finset E),
      (cutEdges G S ∩ M).card = ∑ e ∈ cutEdges G S, (if e ∈ M then 1 else 0) := by
    intro M
    rw [← Finset.sum_filter]
    have hf : (cutEdges G S).filter (fun e => e ∈ M) = cutEdges G S ∩ M := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : 2 * (cutEdges G S).card = ∑ _e ∈ cutEdges G S, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hind M₀, hind M₁, hind M₂, h2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := tripleComplementMult_add_indicators_eq_two hempty e
  omega

/-- Across every vertex cut `S`, the `𝒢₃(M₀, M₁, M₂)`-cut weight is odd iff `S.card` is odd. -/
theorem odd_sum_tripleComplementMult_cutEdges_iff_odd_card
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M₀ M₁ M₂ : Finset E} (hFR : IsFanRaspaudTriple G M₀ M₁ M₂) (S : Finset V) :
    Odd (∑ e ∈ cutEdges G S, tripleComplementMult M₀ M₁ M₂ e) ↔ Odd S.card := by
  rcases hFR with ⟨h0, h1, h2, hempty⟩
  have hcut := sum_tripleComplementMult_cutEdges_eq G hempty S
  have hp0 := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop h0 S
  have hp1 := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop h1 S
  have hp2 := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop h2 S
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega

/-- Every graph admitting a `1`-factor has even total vertex count `Even (Fintype.card V)`. -/
lemma even_fintype_card_of_isOneFactor
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M : Finset E} (hM : IsOneFactor G M) :
    Even (Fintype.card V) := by
  have h := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop hM Finset.univ
  have hcut_empty : cutEdges G (Finset.univ : Finset V) = ∅ := by
    ext e
    simp [cutEdges, outCutEdges, inCutEdges]
  rw [Finset.card_univ, hcut_empty, Finset.empty_inter, Finset.card_empty, add_zero] at h
  exact ⟨(internalEdges G Finset.univ ∩ M).card, by omega⟩

/-- Underlying simple graph of an edge subset `F ⊆ E` on a loopless oriented multigraph `G`. -/
def subSimpleGraph {V E : Type} (G : OrientedGraph V E)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (F : Finset E) : SimpleGraph V where
  Adj x y := ∃ e ∈ F, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun x ⟨e, _, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)⟩

lemma sum_cut_eq_one_implies_mem_tripleBridgeEdges
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ M₂ : Finset E) (S : Finset V)
    (h1 : ∑ e ∈ cutEdges G S, tripleComplementMult M₀ M₁ M₂ e = 1) :
    ∃ e₀ ∈ cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂,
      e₀ ∈ tripleBridgeEdges G M₀ M₁ M₂ := by
  have hsum_supp :
      ∑ e ∈ cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂, tripleComplementMult M₀ M₁ M₂ e = 1 := by
    rw [← h1]
    have hf :
        cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂ =
          (cutEdges G S).filter (fun e => tripleComplementMult M₀ M₁ M₂ e ≠ 0) := by
      ext e
      simp only [Finset.mem_inter, tripleSupportEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.pos_iff_ne_zero]
    rw [hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hz : tripleComplementMult M₀ M₁ M₂ e = 0 <;> simp [hz]
  have hne : (cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_supp
    omega
  rcases hne with ⟨e₀, he₀⟩
  have hsingle : cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂ = {e₀} := by
    ext e
    simp only [Finset.mem_singleton]
    constructor
    · intro he
      by_contra hne_e
      have hsub : ({e₀, e} : Finset E) ⊆ cutEdges G S ∩ tripleSupportEdges M₀ M₁ M₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact he₀
        · rw [Finset.mem_singleton.mp hxe]; exact he
      have hle := Finset.sum_le_sum_of_subset (f := tripleComplementMult M₀ M₁ M₂) hsub
      rw [Finset.sum_pair (Ne.symm hne_e), hsum_supp] at hle
      have hp0 : 0 < tripleComplementMult M₀ M₁ M₂ e₀ :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp he₀).2).2
      have hpe : 0 < tripleComplementMult M₀ M₁ M₂ e :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
      omega
    · rintro rfl; exact he₀
  refine ⟨e₀, he₀, ?_⟩
  rw [tripleBridgeEdges, Finset.mem_filter]
  exact ⟨(Finset.mem_inter.mp he₀).2, ⟨S, hsingle, h1⟩⟩

/-- **Stage-2 Two-Bridge Extension Theorem (`Theorem P2-PetersenTwoBridge-FRImpliesQ4`)**:
for every finite loopless cubic multigraph `G` and every Fan–Raspaud triple `(M₀, M₁, M₂)`, if
`𝒢₃(M₀, M₁, M₂)` has at most `2` bridge edges, then `𝒢₃(M₀, M₁, M₂)` contains a `1`-factor `M₃` of
`G` extending `(M₀, M₁, M₂)` into a valid `4`-packing `IsFourPacking G ![M₀, M₁, M₂, M₃]`. -/
theorem exists_isFourPacking_of_isFanRaspaudTriple_of_card_tripleBridgeEdges_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ M₂ : Finset E} (hFR : IsFanRaspaudTriple G M₀ M₁ M₂)
    (hbr2 : (tripleBridgeEdges G M₀ M₁ M₂).card ≤ 2) :
    ∃ M₃ : Finset E, M₃ ⊆ tripleSupportEdges M₀ M₁ M₂ ∧
      IsOneFactor G M₃ ∧ IsFourPacking G ![M₀, M₁, M₂, M₃] := by
  classical
  let F₃ : Finset E := tripleSupportEdges M₀ M₁ M₂
  let SG₃ : SimpleGraph V := subSimpleGraph G hcubic.1 F₃
  have hno_viol : ∀ u : Set V, ¬ SG₃.IsTutteViolator u := by
    intro u hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let SubU : SG₃.Subgraph := (⊤ : SG₃.Subgraph).deleteVerts u
    let H := SubU.coe
    have hSubU_verts : ∀ x : V, x ∈ SubU.verts ↔ x ∉ u := fun x => by simp [SubU]
    let U : Finset V := u.toFinset
    have hu_ncard : u.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let OddC : Finset H.ConnectedComponent := H.oddComponents.toFinset
    have hodd_ncard : H.oddComponents.ncard = OddC.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    -- Parity of `Fintype.card V`: `OddC.card` and `U.card` have the same parity, so `> ⟹ + 2 ≤`
    have hevenV : Even (Fintype.card V) :=
      even_fintype_card_of_isOneFactor hcubic.1 hFR.1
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
        rw [Set.mem_toFinset]
        simp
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
          have hm : K ∈ OddC := Set.mem_toFinset.mpr ho
          exact (Finset.mem_filter.mp hK).2 hm
        rw [hcomp_card K]
        rcases Nat.not_odd_iff_even.mp hnotOdd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hdvd_oddDiff : 2 ∣ ((∑ K ∈ OddC, (compVerts K).card) + OddC.card) := by
        have h1 : OddC.card = ∑ _K ∈ OddC, 1 := by simp
        rw [h1, ← Finset.sum_add_distrib]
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
    -- Every `e ∈ cutEdges G (compVerts K) ∩ F₃` has its other endpoint in `U`
    have hcut_endpoints :
        ∀ (K : H.ConnectedComponent) {e : E}, e ∈ cutEdges G (compVerts K) ∩ F₃ →
          (G.src e ∈ compVerts K ∧ G.dst e ∈ U) ∨ (G.dst e ∈ compVerts K ∧ G.src e ∈ U) := by
      intro K e he
      rcases Finset.mem_inter.mp he with ⟨he_cut, he_F⟩
      have hcross := (mem_cutEdges_iff G (compVerts K) e).mp he_cut
      rcases hcross with ⟨hsK, hd_notK⟩ | ⟨hs_notK, hdK⟩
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
    let W : H.ConnectedComponent → Finset E := fun K => cutEdges G (compVerts K) ∩ F₃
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
    -- Partition `OddC` into `BrC` (sum = 1) and `HeavyC` (sum ≥ 3)
    let wSum : H.ConnectedComponent → ℕ :=
      fun K => ∑ e ∈ W K, tripleComplementMult M₀ M₁ M₂ e
    have hwSum_eq_cut :
        ∀ K : H.ConnectedComponent,
          wSum K = ∑ e ∈ cutEdges G (compVerts K), tripleComplementMult M₀ M₁ M₂ e := by
      intro K
      dsimp [wSum, W, F₃]
      have hf :
          cutEdges G (compVerts K) ∩ tripleSupportEdges M₀ M₁ M₂ =
            (cutEdges G (compVerts K)).filter (fun e => tripleComplementMult M₀ M₁ M₂ e ≠ 0) := by
        ext e
        simp only [Finset.mem_inter, tripleSupportEdges, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.pos_iff_ne_zero]
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hz : tripleComplementMult M₀ M₁ M₂ e = 0 <;> simp [hz]
    let BrC : Finset H.ConnectedComponent := OddC.filter (fun K => wSum K = 1)
    let HeavyC : Finset H.ConnectedComponent := OddC.filter (fun K => wSum K ≠ 1)
    have hBrC_le_two : BrC.card ≤ 2 := by
      have hex_br : ∀ K : {K // K ∈ BrC}, ∃ e ∈ W K.1, e ∈ tripleBridgeEdges G M₀ M₁ M₂ := by
        intro K
        have hw1 : ∑ e ∈ cutEdges G (compVerts K.1), tripleComplementMult M₀ M₁ M₂ e = 1 := by
          rw [← hwSum_eq_cut K.1]
          exact (Finset.mem_filter.mp K.2).2
        exact sum_cut_eq_one_implies_mem_tripleBridgeEdges G M₀ M₁ M₂ (compVerts K.1) hw1
      let pickBr : {K // K ∈ BrC} → E := fun K => Classical.choose (hex_br K)
      have hpick_memW : ∀ K : {K // K ∈ BrC}, pickBr K ∈ W K.1 :=
        fun K => (Classical.choose_spec (hex_br K)).1
      have hpick_memBr : ∀ K : {K // K ∈ BrC}, pickBr K ∈ tripleBridgeEdges G M₀ M₁ M₂ :=
        fun K => (Classical.choose_spec (hex_br K)).2
      have hinj : Function.Injective pickBr := by
        intro K₁ K₂ heq
        by_contra hne
        have hne_val : K₁.1 ≠ K₂.1 := fun h => hne (Subtype.ext h)
        have h1 := hpick_memW K₁
        have h2 := hpick_memW K₂
        rw [← heq] at h2
        exact Finset.disjoint_left.mp
          (hdisj_W K₁.1 (Finset.mem_filter.mp K₁.2).1 K₂.1 (Finset.mem_filter.mp K₂.2).1 hne_val)
          h1 h2
      have himg_sub : (Finset.univ : Finset {K // K ∈ BrC}).image pickBr ⊆
          tripleBridgeEdges G M₀ M₁ M₂ := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨K, _, rfl⟩
        exact hpick_memBr K
      have hcard_img := (Finset.card_le_card himg_sub).trans hbr2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard_img
      exact hcard_img
    have hHeavy_ge3 : ∀ K ∈ HeavyC, 3 ≤ wSum K := by
      intro K hK
      rcases Finset.mem_filter.mp hK with ⟨hK_odd, hne1⟩
      have hmK : K ∈ H.oddComponents := Set.mem_toFinset.mp hK_odd
      have hodd_card : Odd (compVerts K).card := by
        rw [hcomp_card K]; exact hmK
      have hodd_w : Odd (wSum K) := by
        rw [hwSum_eq_cut K]
        exact (odd_sum_tripleComplementMult_cutEdges_iff_odd_card hcubic.1 hFR (compVerts K)).mpr
          hodd_card
      rcases hodd_w with ⟨m, hm⟩
      omega
    have hOddC_split :
        ∑ K ∈ OddC, wSum K = (∑ K ∈ BrC, wSum K) + (∑ K ∈ HeavyC, wSum K) := by
      have hunion : BrC ∪ HeavyC = OddC := by
        ext K; by_cases h1 : wSum K = 1 <;> simp [BrC, HeavyC, h1]
      have hdisjBH : Disjoint BrC HeavyC := by
        rw [Finset.disjoint_left]
        intro K h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.sum_union hdisjBH, hunion]
    have hOddC_card_split : OddC.card = BrC.card + HeavyC.card := by
      have hunion : BrC ∪ HeavyC = OddC := by
        ext K; by_cases h1 : wSum K = 1 <;> simp [BrC, HeavyC, h1]
      have hdisjBH : Disjoint BrC HeavyC := by
        rw [Finset.disjoint_left]
        intro K h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← hunion, Finset.card_union_of_disjoint hdisjBH]
    have hBr_sum : ∑ K ∈ BrC, wSum K = BrC.card := by
      have hc : ∀ K ∈ BrC, wSum K = 1 := fun K hK => (Finset.mem_filter.mp hK).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    have hHeavy_sum : 3 * HeavyC.card ≤ ∑ K ∈ HeavyC, wSum K := by
      have := Finset.card_nsmul_le_sum HeavyC wSum 3 hHeavy_ge3
      simpa [smul_eq_mul, mul_comm] using this
    have hlow_sum :
        ∑ K ∈ OddC, wSum K = ∑ e ∈ OddC.biUnion W, tripleComplementMult M₀ M₁ M₂ e := by
      rw [Finset.sum_biUnion hdisj_W]
    have hmid_sum :
        ∑ e ∈ OddC.biUnion W, tripleComplementMult M₀ M₁ M₂ e ≤
          ∑ e ∈ U.biUnion (incidentEdges G), tripleComplementMult M₀ M₁ M₂ e :=
      Finset.sum_le_sum_of_subset hsub_incU
    have hbiUnion_le :
        ∀ (S : Finset V),
          ∑ e ∈ S.biUnion (incidentEdges G), tripleComplementMult M₀ M₁ M₂ e ≤
            ∑ v ∈ S, ∑ e ∈ incidentEdges G v, tripleComplementMult M₀ M₁ M₂ e := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion_le :
            ∑ e ∈ incidentEdges G a ∪ s.biUnion (incidentEdges G),
                tripleComplementMult M₀ M₁ M₂ e ≤
              (∑ e ∈ incidentEdges G a, tripleComplementMult M₀ M₁ M₂ e) +
              (∑ e ∈ s.biUnion (incidentEdges G), tripleComplementMult M₀ M₁ M₂ e) := by
          have hinter :=
            Finset.sum_union_inter (s₁ := incidentEdges G a) (s₂ := s.biUnion (incidentEdges G))
              (f := tripleComplementMult M₀ M₁ M₂)
          omega
        exact hunion_le.trans (Nat.add_le_add_left ih _)
    have hhigh_sum :
        ∑ e ∈ U.biUnion (incidentEdges G), tripleComplementMult M₀ M₁ M₂ e ≤ 3 * U.card := by
      refine (hbiUnion_le U).trans ?_
      have hc : ∀ v ∈ U, ∑ e ∈ incidentEdges G v, tripleComplementMult M₀ M₁ M₂ e = 3 :=
        fun v _ => sum_tripleComplementMult_incidentEdges_eq_three hcubic hFR v
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Lift the perfect matching of `SG₃` to `M₃ ⊆ F₃`
  obtain ⟨M, hM⟩ := SG₃.tutte.mpr hno_viol
  have hM_uniq : ∀ v : V, ∃! w : V, M.Adj v w :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate : V → V := fun v => Classical.choose (hM_uniq v)
  have hmate_adj : ∀ v : V, M.Adj v (mate v) := fun v => (Classical.choose_spec (hM_uniq v)).1
  have hmate_uniq : ∀ (v w : V), M.Adj v w → w = mate v :=
    fun v w h => (Classical.choose_spec (hM_uniq v)).2 w h
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v =>
    (hmate_uniq (mate v) v (hmate_adj v).symm).symm
  let pairs : Finset (Sym2 V) := Finset.univ.image (fun v : V => s(v, mate v))
  have hex_edge : ∀ p : {q : Sym2 V // q ∈ pairs}, ∃ e ∈ F₃, s(G.src e, G.dst e) = p.1 := by
    intro p
    rcases Finset.mem_image.mp p.2 with ⟨v, _, hp_eq⟩
    have hadjSG : SG₃.Adj v (mate v) := M.adj_sub (hmate_adj v)
    rcases hadjSG with ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2]⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2, Sym2.eq_swap]⟩
  let pickEdge : {q : Sym2 V // q ∈ pairs} → E := fun p => Classical.choose (hex_edge p)
  have hpick_mem : ∀ p : {q : Sym2 V // q ∈ pairs}, pickEdge p ∈ F₃ :=
    fun p => (Classical.choose_spec (hex_edge p)).1
  have hpick_spec : ∀ p : {q : Sym2 V // q ∈ pairs},
      s(G.src (pickEdge p), G.dst (pickEdge p)) = p.1 :=
    fun p => (Classical.choose_spec (hex_edge p)).2
  let M₃ : Finset E := Finset.univ.image pickEdge
  have hM3_sub : M₃ ⊆ F₃ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact hpick_mem p
  have hM3_one : IsOneFactor G M₃ := by
    intro v
    let pv : {q : Sym2 V // q ∈ pairs} :=
      ⟨s(v, mate v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
    have hsingle : incidentEdges G v ∩ M₃ = {pickEdge pv} := by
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
  refine ⟨M₃, hM3_sub, hM3_one, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact hFR.1
    · exact hFR.2.1
    · exact hFR.2.2.1
    · exact hM3_one
  · intro e
    have hcard :
        ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ (![M₀, M₁, M₂, M₃] : Fin 4 → Finset E) i)).card =
          ∑ i : Fin 4, (if e ∈ (![M₀, M₁, M₂, M₃] : Fin 4 → Finset E) i then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard, Fin.sum_univ_four]
    have hnot3 : ¬ (e ∈ M₀ ∧ e ∈ M₁ ∧ e ∈ M₂) := by
      rintro ⟨h0, h1, h2⟩
      have hm : e ∈ M₀ ∩ M₁ ∩ M₂ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0, h1⟩, h2⟩
      rw [hFR.2.2.2] at hm
      exact Finset.notMem_empty e hm
    by_cases he3 : e ∈ M₃
    · have heF : 0 < tripleComplementMult M₀ M₁ M₂ e :=
        (Finset.mem_filter.mp (hM3_sub he3)).2
      unfold tripleComplementMult at heF
      dsimp
      by_cases h0 : e ∈ M₀ <;> by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;>
        simp_all
    · dsimp
      by_cases h0 : e ∈ M₀ <;> by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;>
        simp_all

end TruthMines.BergeFulkersonConjecture
