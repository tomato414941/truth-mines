import Mathlib.Combinatorics.SimpleGraph.Tutte
import TruthMines.BergeFulkersonConjecture.Stage2TwoBridge

/-!
# Weighted `2`-Factor Splitting and `4`-Packing Completion to Berge–Fulkerson `6`-Covers

Proves the general weighted `2`-factor splitting theorem
`exists_two_oneFactors_of_twoRegularWeight_of_even_components` via Tutte's `1`-factor theorem on
loopless oriented multigraphs, together with its application to the residual `2`-factor
`Z(M) = 2E(G) - (M₀ + M₁ + M₂ + M₃)` of any `4`-packing `IsFourPacking G M`:
- Every edge weight `z : E → ℕ` bounded by `2` with weighted vertex degree `2` at every vertex has
  even weighted cut capacity across every vertex subset `S ⊆ W`.
- Whenever every connected component of the positive-support simple graph `{e : E | 0 < z e}` has
  even vertex count, `2 * OddC.card ≤ 2 * U.card` excludes all Tutte violators, yielding two
  `1`-factors `N₀, N₁` of `H` whose indicator sum equals `z` on every edge.
- Specializing to `quadComplementMult M` proves that every `4`-packing `M` whose residual support
  `quadSupportEdges M` has no odd connected components extends to `HasBergeFulkersonCover G`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### General Weighted `2`-Regular Multigraph Identities and Even-Component Splitting -/

/-- Weighted handshaking identity on vertex subsets `S ⊆ W` for any loopless oriented multigraph
`H : OrientedGraph W E` and edge multiplicity `z : E → ℕ`:
`∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e = 2 * (∑ e ∈ internalEdges H S, z e) + ∑ e ∈ cutEdges H S, z e`. -/
theorem sum_incidentEdges_weight_eq_two_mul_internal_add_cut
    {W E : Type} [Fintype E] [DecidableEq W] [DecidableEq E]
    {H : OrientedGraph W E} (hloop : ∀ e : E, H.src e ≠ H.dst e)
    (z : E → ℕ) (S : Finset W) :
    ∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e =
      2 * (∑ e ∈ internalEdges H S, z e) + ∑ e ∈ cutEdges H S, z e := by
  have hinc_split :
      ∀ w : W,
        ∑ e ∈ incidentEdges H w, z e =
          (∑ e ∈ Finset.univ.filter (fun e : E => H.src e = w), z e) +
          (∑ e ∈ Finset.univ.filter (fun e : E => H.dst e = w), z e) := by
    intro w
    have heq :
        incidentEdges H w =
          Finset.univ.filter (fun e : E => H.src e = w) ∪
          Finset.univ.filter (fun e : E => H.dst e = w) := by
      ext e
      simp only [incidentEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj :
        Disjoint (Finset.univ.filter (fun e : E => H.src e = w))
          (Finset.univ.filter (fun e : E => H.dst e = w)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hloop e (h1.2.trans h2.2.symm)
    rw [heq, Finset.sum_union hdisj]
  have hZ :
      (∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e : ℤ) =
        2 * (∑ e ∈ internalEdges H S, z e : ℤ) + (∑ e ∈ cutEdges H S, z e : ℤ) := by
    have h1 :
        (∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e : ℤ) =
          (∑ w ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => H.src e = w), (z e : ℤ)) +
          (∑ w ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => H.dst e = w), (z e : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact_mod_cast hinc_split w
    rw [h1, sum_endpoint_in_set_eq S H.src (fun e => (z e : ℤ)),
      sum_endpoint_in_set_eq S H.dst (fun e => (z e : ℤ)), ← Finset.sum_add_distrib]
    have hrhs :
        2 * (∑ e ∈ internalEdges H S, z e : ℤ) + (∑ e ∈ cutEdges H S, z e : ℤ) =
          ∑ e : E,
            ((if e ∈ internalEdges H S then 2 * (z e : ℤ) else 0) +
             (if e ∈ cutEdges H S then (z e : ℤ) else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hi : Finset.univ.filter (fun x => x ∈ internalEdges H S) = internalEdges H S := by
        ext e; simp
      have hc : Finset.univ.filter (fun x => x ∈ cutEdges H S) = cutEdges H S := by
        ext e; simp
      rw [hi, hc, Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : H.src e ∈ S <;> by_cases hd : H.dst e ∈ S <;>
      simp [internalEdges, cutEdges, outCutEdges, inCutEdges, hs, hd, two_mul]
  exact_mod_cast hZ

/-- Every weighted `2`-regular edge multiplicity `z : E → ℕ` on a loopless multigraph `H` has even
cut weight across every vertex subset `S ⊆ W`. -/
theorem even_sum_cutEdges_of_twoRegularWeight
    {W E : Type} [Fintype E] [DecidableEq W] [DecidableEq E]
    {H : OrientedGraph W E} (hloop : ∀ e : E, H.src e ≠ H.dst e)
    {z : E → ℕ} (hdeg : ∀ w : W, ∑ e ∈ incidentEdges H w, z e = 2) (S : Finset W) :
    Even (∑ e ∈ cutEdges H S, z e) := by
  have hhand := sum_incidentEdges_weight_eq_two_mul_internal_add_cut hloop z S
  have hlhs : ∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e = 2 * S.card := by
    have hc : ∀ w ∈ S, ∑ e ∈ incidentEdges H w, z e = 2 := fun w _ => hdeg w
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hlhs] at hhand
  exact ⟨S.card - ∑ e ∈ internalEdges H S, z e, by omega⟩

/-- **General Even-Component Weighted `2`-Factor Splitting Theorem**:
let `H : OrientedGraph W E` be a finite loopless multigraph and `z : E → ℕ` satisfy `z e ≤ 2` for
all `e` and `∑_{e ∈ ∂(w)} z e = 2` for all `w : W`. If every connected component of the positive
support simple graph `subSimpleGraph H hloop {e | 0 < z e}` has even vertex cardinality, then there
exist two `1`-factors `N₀, N₁` of `H` such that `(if e ∈ N₀ then 1 else 0) + (if e ∈ N₁ then 1 else 0) = z e`
for every `e : E`. -/
theorem exists_two_oneFactors_of_twoRegularWeight_of_even_components
    {W E : Type} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    {H : OrientedGraph W E} (hloop : ∀ e : E, H.src e ≠ H.dst e)
    {z : E → ℕ} (hle2 : ∀ e : E, z e ≤ 2)
    (hdeg : ∀ w : W, ∑ e ∈ incidentEdges H w, z e = 2)
    (heven_comp :
      ∀ K : (subSimpleGraph H hloop (Finset.univ.filter (fun e => 0 < z e))).ConnectedComponent,
        Even K.supp.ncard) :
    ∃ N₀ N₁ : Finset E,
      IsOneFactor H N₀ ∧ IsOneFactor H N₁ ∧
      ∀ e : E, (if e ∈ N₀ then 1 else 0) + (if e ∈ N₁ then 1 else 0) = z e := by
  classical
  let F : Finset E := Finset.univ.filter (fun e => 0 < z e)
  let SG : SimpleGraph W := subSimpleGraph H hloop F
  have hno_viol : ∀ u : Set W, ¬ SG.IsTutteViolator u := by
    intro u hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let SubU : SG.Subgraph := (⊤ : SG.Subgraph).deleteVerts u
    let HU := SubU.coe
    have hSubU_verts : ∀ x : W, x ∈ SubU.verts ↔ x ∉ u := fun x => by simp [SubU]
    let U : Finset W := u.toFinset
    have hu_ncard : u.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let OddC : Finset HU.ConnectedComponent := HU.oddComponents.toFinset
    have hodd_ncard : HU.oddComponents.ncard = OddC.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let compVerts : HU.ConnectedComponent → Finset W :=
      fun K => K.supp.toFinset.image Subtype.val
    have hcomp_card : ∀ K : HU.ConnectedComponent, (compVerts K).card = K.supp.ncard := by
      intro K
      dsimp [compVerts]
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
    have hcomp_notMem_u : ∀ (K : HU.ConnectedComponent) {x : W}, x ∈ compVerts K → x ∉ u := by
      intro K x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (hSubU_verts a.1).mp a.2
    have hdisj_compVerts :
        ∀ K₁ ∈ (Finset.univ : Finset HU.ConnectedComponent),
        ∀ K₂ ∈ (Finset.univ : Finset HU.ConnectedComponent),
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
        (SimpleGraph.pairwise_disjoint_supp_connectedComponent HU hne) ha1 ha2
    have hcut_endpoints :
        ∀ (K : HU.ConnectedComponent) {e : E}, e ∈ cutEdges H (compVerts K) ∩ F →
          (H.src e ∈ compVerts K ∧ H.dst e ∈ U) ∨ (H.dst e ∈ compVerts K ∧ H.src e ∈ U) := by
      intro K e he
      rcases Finset.mem_inter.mp he with ⟨he_cut, he_F⟩
      rcases (mem_cutEdges_iff H (compVerts K) e).mp he_cut with ⟨hsK, hd_notK⟩ | ⟨hs_notK, hdK⟩
      · refine Or.inl ⟨hsK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hd_not_u
        rcases Finset.mem_image.mp hsK with ⟨a, ha_supp, hsa⟩
        rw [Set.mem_toFinset] at ha_supp
        let b : SubU.verts := ⟨H.dst e, (hSubU_verts (H.dst e)).mpr hd_not_u⟩
        have hadjHU : HU.Adj a b := by
          simp only [HU, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨(hSubU_verts a.1).mp a.2, hd_not_u, ⟨e, he_F, Or.inl ⟨hsa.symm, rfl⟩⟩⟩
        have hb_supp : b ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha_supp ⊢
          rw [← ha_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjHU.symm.reachable
        exact hd_notK (Finset.mem_image.mpr ⟨b, Set.mem_toFinset.mpr hb_supp, rfl⟩)
      · refine Or.inr ⟨hdK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hs_not_u
        rcases Finset.mem_image.mp hdK with ⟨b, hb_supp, hdb⟩
        rw [Set.mem_toFinset] at hb_supp
        let a : SubU.verts := ⟨H.src e, (hSubU_verts (H.src e)).mpr hs_not_u⟩
        have hadjHU : HU.Adj a b := by
          simp only [HU, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨hs_not_u, (hSubU_verts b.1).mp b.2, ⟨e, he_F, Or.inl ⟨rfl, hdb.symm⟩⟩⟩
        have ha_supp : a ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb_supp ⊢
          rw [← hb_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjHU.reachable
        exact hs_notK (Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr ha_supp, rfl⟩)
    let B : HU.ConnectedComponent → Finset E := fun K => cutEdges H (compVerts K) ∩ F
    have hdisj_B : ∀ K₁ ∈ OddC, ∀ K₂ ∈ OddC, K₁ ≠ K₂ → Disjoint (B K₁) (B K₂) := by
      intro K₁ _ K₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hep1 := hcut_endpoints K₁ he1
      have hep2 := hcut_endpoints K₂ he2
      have hcommon : ∃ x : W, x ∈ compVerts K₁ ∧ x ∈ compVerts K₂ := by
        rcases hep1 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;> rcases hep2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
        · exact ⟨H.src e, hs1, hs2⟩
        · exact False.elim ((hcomp_notMem_u K₂ hd2) (Set.mem_toFinset.mp hd1))
        · exact False.elim ((hcomp_notMem_u K₁ hd1) (Set.mem_toFinset.mp hd2))
        · exact ⟨H.dst e, hd1, hd2⟩
      rcases hcommon with ⟨x, hx1, hx2⟩
      exact Finset.disjoint_left.mp
        (hdisj_compVerts K₁ (Finset.mem_univ _) K₂ (Finset.mem_univ _) hne) hx1 hx2
    have hsub_incU : OddC.biUnion B ⊆ U.biUnion (incidentEdges H) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨K, _, heK⟩
      rcases hcut_endpoints K heK with ⟨_, hdU⟩ | ⟨_, hsU⟩
      · exact Finset.mem_biUnion.mpr
          ⟨H.dst e, hdU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨H.src e, hsU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    -- Every `K ∈ OddC` has `2 ≤ ∑ e ∈ B K, z e`
    have hB_ge_two : ∀ K ∈ OddC, 2 ≤ ∑ e ∈ B K, z e := by
      intro K hK
      have hmK : K ∈ HU.oddComponents := Set.mem_toFinset.mp hK
      have hoddK : Odd (compVerts K).card := by rw [hcomp_card K]; exact hmK
      have hsum_eq : ∑ e ∈ B K, z e = ∑ e ∈ cutEdges H (compVerts K), z e := by
        dsimp [B, F]
        have hf :
            cutEdges H (compVerts K) ∩ Finset.univ.filter (fun e => 0 < z e) =
              (cutEdges H (compVerts K)).filter (fun e => z e ≠ 0) := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.pos_iff_ne_zero]
        rw [hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hz : z e = 0 <;> simp [hz]
      have heven_cut : Even (∑ e ∈ B K, z e) := by
        rw [hsum_eq]
        exact even_sum_cutEdges_of_twoRegularWeight hloop hdeg (compVerts K)
      -- Cannot be `0`: otherwise `compVerts K` equals an entire connected component of `SG`!
      have hne_zero : ∑ e ∈ B K, z e ≠ 0 := by
        intro hzero
        rcases hoddK.pos.ne' with _
        have hKne : (compVerts K).Nonempty := Finset.card_pos.mp hoddK.pos
        rcases hKne with ⟨w₀, hw₀⟩
        let C₀ : SG.ConnectedComponent := SG.connectedComponentMk w₀
        -- Show `(compVerts K : Set W) = C₀.supp`
        have hsupp_eq : C₀.supp = (compVerts K : Set W) := by
          ext y
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe]
          constructor
          · intro hy
            have hreach : SG.Reachable w₀ y := SimpleGraph.ConnectedComponent.eq.mp hy.symm
            rcases hreach with ⟨p⟩
            have hwalk : ∀ {x₁ x₂ : W}, SG.Walk x₁ x₂ → x₁ ∈ compVerts K → x₂ ∈ compVerts K := by
              intro x₁ x₂ pw hxK
              induction pw with
              | nil => exact hxK
              | @cons a b c hab _ ih =>
                have hbK : b ∈ compVerts K := by
                  by_contra hb_not
                  rcases hab with ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                  · have he_cut : e ∈ cutEdges H (compVerts K) := by
                      rw [mem_cutEdges_iff]; exact Or.inl ⟨h1.symm ▸ hxK, h2.symm ▸ hb_not⟩
                    have heB : e ∈ B K := Finset.mem_inter.mpr ⟨he_cut, heF⟩
                    have hle := Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _) heB
                    have hpos : 0 < z e := (Finset.mem_filter.mp heF).2
                    omega
                  · have he_cut : e ∈ cutEdges H (compVerts K) := by
                      rw [mem_cutEdges_iff]; exact Or.inr ⟨h1.symm ▸ hb_not, h2.symm ▸ hxK⟩
                    have heB : e ∈ B K := Finset.mem_inter.mpr ⟨he_cut, heF⟩
                    have hle := Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _) heB
                    have hpos : 0 < z e := (Finset.mem_filter.mp heF).2
                    omega
                exact ih hbK
            exact hwalk p hw₀
          · intro hy
            have hwalkSG :
                ∀ {a₁ a₂ : SubU.verts}, HU.Walk a₁ a₂ → SG.Reachable a₁.1 a₂.1 := by
              intro a₁ a₂ pw
              induction pw with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons p q _ hpq _ ih =>
                exact (SubU.adj_sub hpq).reachable.trans ih
            rcases Finset.mem_image.mp hw₀ with ⟨a₀, ha₀, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨ay, hay, rfl⟩
            rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at ha₀ hay
            have hreachHU : HU.Reachable a₀ ay :=
              SimpleGraph.ConnectedComponent.eq.mp (ha₀.trans hay.symm)
            rcases hreachHU with ⟨p⟩
            exact SimpleGraph.ConnectedComponent.eq.mpr (hwalkSG p).symm
        have hevC : Even C₀.supp.ncard := heven_comp C₀
        rw [hsupp_eq, Set.ncard_coe_finset] at hevC
        rcases hevC with ⟨m1, hm1⟩
        rcases hoddK with ⟨m2, hm2⟩
        omega
      rcases heven_cut with ⟨m, hm⟩
      omega
    have hlow : 2 * OddC.card ≤ ∑ K ∈ OddC, ∑ e ∈ B K, z e := by
      have := Finset.card_nsmul_le_sum OddC (fun K => ∑ e ∈ B K, z e) 2 hB_ge_two
      simpa [smul_eq_mul, mul_comm] using this
    have hmid : ∑ K ∈ OddC, ∑ e ∈ B K, z e ≤ ∑ e ∈ U.biUnion (incidentEdges H), z e := by
      rw [← Finset.sum_biUnion hdisj_B]
      exact Finset.sum_le_sum_of_subset (f := z) hsub_incU
    have hbiUnion_le :
        ∀ (S : Finset W),
          ∑ e ∈ S.biUnion (incidentEdges H), z e ≤
            ∑ w ∈ S, ∑ e ∈ incidentEdges H w, z e := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hinter :=
          Finset.sum_union_inter (s₁ := incidentEdges H a) (s₂ := s.biUnion (incidentEdges H))
            (f := z)
        have hunion_le :
            ∑ e ∈ incidentEdges H a ∪ s.biUnion (incidentEdges H), z e ≤
              (∑ e ∈ incidentEdges H a, z e) + ∑ e ∈ s.biUnion (incidentEdges H), z e := by
          omega
        exact hunion_le.trans (Nat.add_le_add_left ih _)
    have hhigh : ∑ e ∈ U.biUnion (incidentEdges H), z e ≤ 2 * U.card := by
      refine (hbiUnion_le U).trans ?_
      have hc : ∀ w ∈ U, ∑ e ∈ incidentEdges H w, z e = 2 := fun w _ => hdeg w
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hu_ncard, hodd_ncard] at hviol
    omega
  -- Extract perfect matching `M_SG` of `SG` and lift to `N₀ ⊆ F`
  obtain ⟨M_SG, hM_SG⟩ := SG.tutte.mpr hno_viol
  have hM_uniq : ∀ w : W, ∃! y : W, M_SG.Adj w y :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM_SG
  let mate : W → W := fun w => Classical.choose (hM_uniq w)
  have hmate_adj : ∀ w : W, M_SG.Adj w (mate w) := fun w => (Classical.choose_spec (hM_uniq w)).1
  have hmate_uniq : ∀ (w y : W), M_SG.Adj w y → y = mate w :=
    fun w y h => (Classical.choose_spec (hM_uniq w)).2 y h
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w =>
    (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  let pairs : Finset (Sym2 W) := Finset.univ.image (fun w : W => s(w, mate w))
  have hex_edge : ∀ p : {q : Sym2 W // q ∈ pairs}, ∃ e ∈ F, s(H.src e, H.dst e) = p.1 := by
    intro p
    rcases Finset.mem_image.mp p.2 with ⟨w, _, hp_eq⟩
    have hadjSG : SG.Adj w (mate w) := M_SG.adj_sub (hmate_adj w)
    rcases hadjSG with ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2]⟩
    · exact ⟨e, heF, by rw [← hp_eq, h1, h2, Sym2.eq_swap]⟩
  let pickEdge : {q : Sym2 W // q ∈ pairs} → E := fun p => Classical.choose (hex_edge p)
  have hpick_mem : ∀ p : {q : Sym2 W // q ∈ pairs}, pickEdge p ∈ F :=
    fun p => (Classical.choose_spec (hex_edge p)).1
  have hpick_spec : ∀ p : {q : Sym2 W // q ∈ pairs},
      s(H.src (pickEdge p), H.dst (pickEdge p)) = p.1 :=
    fun p => (Classical.choose_spec (hex_edge p)).2
  let N₀ : Finset E := Finset.univ.image pickEdge
  have hN0_sub : N₀ ⊆ F := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact hpick_mem p
  have hN0_one : IsOneFactor H N₀ := by
    intro w
    let pw : {q : Sym2 W // q ∈ pairs} :=
      ⟨s(w, mate w), Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩
    have hsingle : incidentEdges H w ∩ N₀ = {pickEdge pw} := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hinc, heN⟩
        rcases Finset.mem_image.mp heN with ⟨q, _, rfl⟩
        have hw_in_q : w ∈ q.1 := by
          rw [← hpick_spec q, Sym2.mem_iff]
          rw [incidentEdges, Finset.mem_filter] at hinc
          rcases hinc.2 with h1 | h2
          · exact Or.inr h1.symm
          · exact Or.inl h2.symm
        rcases Finset.mem_image.mp q.2 with ⟨u, _, hqu⟩
        rw [← hqu, Sym2.mem_iff] at hw_in_q
        have hqp : q = pw := by
          apply Subtype.ext
          dsimp [pw]
          rw [← hqu]
          rcases hw_in_q with rfl | rfl
          · rfl
          · rw [hmate_inv u, Sym2.eq_swap]
        rw [hqp]
      · rintro rfl
        refine ⟨?_, Finset.mem_image.mpr ⟨pw, Finset.mem_univ pw, rfl⟩⟩
        rw [incidentEdges, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hw_mem : w ∈ s(H.src (pickEdge pw), H.dst (pickEdge pw)) := by
          rw [hpick_spec pw]; exact Sym2.mem_mk_left w (mate w)
        rcases Sym2.mem_iff.mp hw_mem with h1 | h2
        · exact Or.inr h1.symm
        · exact Or.inl h2.symm
    rw [hsingle, Finset.card_singleton]
  -- Every `z e = 2` edge is necessarily in `N₀`
  have hz2_mem_N0 : ∀ e : E, z e = 2 → e ∈ N₀ := by
    intro e hze2
    have hsrc_inc : e ∈ incidentEdges H (H.src e) := by
      rw [incidentEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ e, Or.inr rfl⟩
    have hcard1 : (incidentEdges H (H.src e) ∩ N₀).card = 1 := hN0_one (H.src e)
    rcases Finset.card_eq_one.mp hcard1 with ⟨f, hf⟩
    have hf_mem : f ∈ incidentEdges H (H.src e) ∩ N₀ := by
      rw [hf]; exact Finset.mem_singleton_self f
    rcases Finset.mem_inter.mp hf_mem with ⟨hf_inc, hf_N0⟩
    have hf_pos : 0 < z f := (Finset.mem_filter.mp (hN0_sub hf_N0)).2
    have hfe : f = e := by
      by_contra hne
      have hsub : ({f, e} : Finset E) ⊆ incidentEdges H (H.src e) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact hf_inc
        · rw [Finset.mem_singleton.mp hxe]; exact hsrc_inc
      have hle := Finset.sum_le_sum_of_subset (f := z) hsub
      rw [Finset.sum_pair hne, hdeg (H.src e)] at hle
      omega
    rw [← hfe]
    exact hf_N0
  let N₁ : Finset E := Finset.univ.filter (fun e => z e - (if e ∈ N₀ then 1 else 0) = 1)
  have hsum_ind : ∀ e : E, (if e ∈ N₀ then 1 else 0) + (if e ∈ N₁ then 1 else 0) = z e := by
    intro e
    have hle := hle2 e
    by_cases he0 : e ∈ N₀
    · have hpos : 0 < z e := (Finset.mem_filter.mp (hN0_sub he0)).2
      have hmem1 : e ∈ N₁ ↔ z e = 2 := by
        simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and, he0, ↓reduceIte]
        omega
      by_cases hz2 : z e = 2
      · have he1 : e ∈ N₁ := hmem1.mpr hz2
        simp [he0, he1, hz2]
      · have he1 : e ∉ N₁ := fun h => hz2 (hmem1.mp h)
        have hz1 : z e = 1 := by omega
        simp [he0, he1, hz1]
    · have hnot2 : z e ≠ 2 := fun h2 => he0 (hz2_mem_N0 e h2)
      have hmem1 : e ∈ N₁ ↔ z e = 1 := by
        simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and, he0, ↓reduceIte,
          Nat.sub_zero]
      by_cases hz1 : z e = 1
      · have he1 : e ∈ N₁ := hmem1.mpr hz1
        simp [he0, he1, hz1]
      · have he1 : e ∉ N₁ := fun h => hz1 (hmem1.mp h)
        have hz0 : z e = 0 := by omega
        simp [he0, he1, hz0]
  have hN1_one : IsOneFactor H N₁ := by
    intro w
    have hind : ∀ (N : Finset E),
        (incidentEdges H w ∩ N).card = ∑ e ∈ incidentEdges H w, (if e ∈ N then 1 else 0) := by
      intro N
      rw [← Finset.sum_filter]
      have hf : (incidentEdges H w).filter (fun e => e ∈ N) = incidentEdges H w ∩ N := by
        ext e; simp
      rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
    have htot :
        (incidentEdges H w ∩ N₀).card + (incidentEdges H w ∩ N₁).card =
          ∑ e ∈ incidentEdges H w, z e := by
      rw [hind N₀, hind N₁, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => hsum_ind e
    rw [hN0_one w, hdeg w] at htot
    omega
  exact ⟨N₀, N₁, hN0_one, hN1_one, hsum_ind⟩

/-! ### Specialization to the Residual `2`-Factor `Z(M)` of a `4`-Packing `IsFourPacking G M` -/

/-- Multiplicity of edge `e` in the `2`-regular residual factor
`Z(M) = 2E(G) - (M₀ + M₁ + M₂ + M₃)` of a `4`-packing `M`. -/
def quadComplementMult {E : Type} [DecidableEq E]
    (M : Fin 4 → Finset E) (e : E) : ℕ :=
  2 - ∑ i : Fin 4, (if e ∈ M i then 1 else 0)

/-- Positive-support edge set `{e ∈ E : quadComplementMult M e > 0}` of `Z(M)`. -/
def quadSupportEdges {E : Type} [Fintype E] [DecidableEq E]
    (M : Fin 4 → Finset E) : Finset E :=
  Finset.univ.filter (fun e => 0 < quadComplementMult M e)

lemma quadComplementMult_le_two {E : Type} [DecidableEq E]
    (M : Fin 4 → Finset E) (e : E) :
    quadComplementMult M e ≤ 2 := by
  unfold quadComplementMult
  omega

lemma quadComplementMult_add_indicators_eq_two
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E}
    (hpack : IsFourPacking G M) (e : E) :
    quadComplementMult M e + ∑ i : Fin 4, (if e ∈ M i then 1 else 0) = 2 := by
  have hle : ∑ i : Fin 4, (if e ∈ M i then 1 else 0) ≤ 2 := by
    have hcard :
        ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ M i)).card =
          ∑ i : Fin 4, (if e ∈ M i then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [← hcard]
    exact hpack.2 e
  unfold quadComplementMult
  omega

/-- Every vertex `v` of a loopless cubic multigraph `G` has exact weighted degree `2` in `Z(M)`
for any `4`-packing `IsFourPacking G M`. -/
theorem sum_quadComplementMult_incidentEdges_eq_two
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M) (v : V) :
    ∑ e ∈ incidentEdges G v, quadComplementMult M e = 2 := by
  have htwo :
      ∑ e ∈ incidentEdges G v,
        (quadComplementMult M e + ∑ i : Fin 4, (if e ∈ M i then 1 else 0)) =
      2 * (incidentEdges G v).card := by
    have hc : ∀ e ∈ incidentEdges G v,
        quadComplementMult M e + ∑ i : Fin 4, (if e ∈ M i then 1 else 0) = 2 :=
      fun e _ => quadComplementMult_add_indicators_eq_two hpack e
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_comm] at htwo
  have hind : ∀ i : Fin 4,
      ∑ e ∈ incidentEdges G v, (if e ∈ M i then 1 else 0) = 1 := by
    intro i
    rw [← Finset.sum_filter]
    have hf : (incidentEdges G v).filter (fun e => e ∈ M i) = incidentEdges G v ∩ M i := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one, hpack.1 i v]
  have h4 : ∑ i : Fin 4, ∑ e ∈ incidentEdges G v, (if e ∈ M i then 1 else 0) = 4 := by
    rw [Finset.sum_congr rfl (fun i _ => hind i)]
    simp
  rw [h4, card_incidentEdges_of_isLooplessCubic hcubic v] at htwo
  omega

/-- Exact cut-boundary identity for `Z(M) = 2E(G) - (M₀ + M₁ + M₂ + M₃)`:
`∑_{e ∈ ∂_G(S)} quadComplementMult M e + ∑_{i : Fin 4} |∂_G(S) ∩ M i| = 2|∂_G(S)|`. -/
theorem sum_quadComplementMult_cutEdges_eq
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E}
    (hpack : IsFourPacking G M) (S : Finset V) :
    (∑ e ∈ cutEdges G S, quadComplementMult M e) +
      ∑ i : Fin 4, (cutEdges G S ∩ M i).card =
      2 * (cutEdges G S).card := by
  have hind : ∀ i : Fin 4,
      (cutEdges G S ∩ M i).card = ∑ e ∈ cutEdges G S, (if e ∈ M i then 1 else 0) := by
    intro i
    rw [← Finset.sum_filter]
    have hf : (cutEdges G S).filter (fun e => e ∈ M i) = cutEdges G S ∩ M i := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  have hswap :
      ∑ i : Fin 4, (cutEdges G S ∩ M i).card =
        ∑ e ∈ cutEdges G S, ∑ i : Fin 4, (if e ∈ M i then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => hind i), Finset.sum_comm]
  have h2 : 2 * (cutEdges G S).card = ∑ _e ∈ cutEdges G S, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hswap, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => quadComplementMult_add_indicators_eq_two hpack e

/-- **`4`-Packing Even-Residual Completion Theorem**:
if `M : Fin 4 → Finset E` is a `4`-packing of a loopless cubic multigraph `G` and every connected
component of `subSimpleGraph G hcubic.1 (quadSupportEdges M)` has even vertex cardinality, then
`G` admits a Berge–Fulkerson `6`-cover (`HasBergeFulkersonCover G`). -/
theorem hasBergeFulkersonCover_of_isFourPacking_of_even_components
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    (heven :
      ∀ K : (subSimpleGraph G hcubic.1 (quadSupportEdges M)).ConnectedComponent,
        Even K.supp.ncard) :
    HasBergeFulkersonCover G := by
  obtain ⟨N₀, N₁, hN0, hN1, hsumN⟩ :=
    exists_two_oneFactors_of_twoRegularWeight_of_even_components hcubic.1
      (quadComplementMult_le_two M)
      (sum_quadComplementMult_incidentEdges_eq_two hcubic hpack)
      heven
  let F6 : Fin 6 → Finset E := ![M 0, M 1, M 2, M 3, N₀, N₁]
  refine ⟨F6, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hpack.1 0
    · exact hpack.1 1
    · exact hpack.1 2
    · exact hpack.1 3
    · exact hN0
    · exact hN1
  · intro e
    have hcard :
        ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ F6 i)).card =
          ∑ i : Fin 6, (if e ∈ F6 i then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard, Fin.sum_univ_six]
    have hq := quadComplementMult_add_indicators_eq_two hpack e
    rw [Fin.sum_univ_four] at hq
    have hn := hsumN e
    change (if e ∈ M 0 then 1 else 0) + (if e ∈ M 1 then 1 else 0) +
      (if e ∈ M 2 then 1 else 0) + (if e ∈ M 3 then 1 else 0) +
      (if e ∈ N₀ then 1 else 0) + (if e ∈ N₁ then 1 else 0) = 2
    omega

end TruthMines.BergeFulkersonConjecture
