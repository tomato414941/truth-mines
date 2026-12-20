import TruthMines.BergeFulkersonConjecture.ResidualTwoFactor

/-!
# Stage 3 Phase B: Odd `4`-Cut Structure, Disjoint-Pair Complementarity, and Odd-Cycle Trapping

Proves the unconditional structural theorems governing `4`-edge-connected pair-complements
`ℋ(M_a, M_b) = 2E(G) - M_a - M_b` and `4`-packings `𝒬₄(G)` in Stage 3 Phase B:
1. `b4TwoGadget_oddFourCut`, `disjoint_of_nonSingletonOddSixEC`, and
   `hasBergeFulkersonCover_of_nonSingletonOddSixEC` (`Theorem H4-NonSingletonOdd6EC-Implies-4Colorable`):
   on any simple triangle-free loopless cubic graph `G` (`|V| ≥ 6`), every shared edge
   `e₀ ∈ M₀ ∩ M₁` induces a `3`-vertex `B4-2` odd `4`-cut `T = {u₁, x₁, y₁}` of `ℋ(M₀, M₁)`;
   hence if every non-singleton odd shore (`3 ≤ |S| ≤ |V| - 3`) has `ℋ(M₀, M₁)`-cut `≥ 6`, then
   `M₀ ∩ M₁ = ∅` and `G` is `3`-edge-colorable (admitting `HasBergeFulkersonCover G`).
2. `pairComplement_cut_add_complPair_eq` and `not_disjoint_pairs_both_le_four_of_five_le_cutEdges`
   (`Lemma Q4-4EC-Odd4Cut-PairTable`): for every `4`-packing `M` and complementary index pairs
   `{a, b} ⊔ {c, d} = Fin 4`, `|∂_{ℋ_{a,b}}(S)| + |∂_{ℋ_{c,d}}(S)| = 2|∂_G(S)| + |∂_{Z(M)}(S)|`,
   ruling out disjoint `≤ 4`-cut pairs across any `≥ 5`-cut of `G`.
3. `exists_internal_odd_component_of_odd_card_of_quadCut_eq_zero` and
   `oddFourCut_shoreFourColorable_or_exists_internal_odd_component`
   (`Theorem Q4-Odd4Cut-ObstructionShore-TrapsOddCycle`): every odd `4`-cut shore `S` of `ℋ(M_a, M_b)`
   whose exterior contraction `shoreQuotientGraph G S` does not admit a `4`-`1`-factor decomposition
   of `ℋ(M_a, M_b)` traps at least one odd-sized connected component of `quadSupportEdges M`
   strictly inside `S`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### Simple and Triangle-Free Oriented Cubic Graphs & `B4-2` Odd `4`-Cut Theorem -/

/-- `G` has no loops and no parallel edges. -/
def IsSimpleOrientedGraph {V E : Type} (G : OrientedGraph V E) : Prop :=
  (∀ e : E, G.src e ≠ G.dst e) ∧
  (∀ e₁ e₂ : E, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)

/-- `G` contains no `3`-cycle on three distinct vertices. -/
def IsTriangleFreeOrientedGraph {V E : Type} (G : OrientedGraph V E) : Prop :=
  ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
    ¬ ((∃ e : E, s(G.src e, G.dst e) = s(x, y)) ∧
       (∃ e : E, s(G.src e, G.dst e) = s(y, z)) ∧
       (∃ e : E, s(G.src e, G.dst e) = s(x, z)))

/-- Two disjoint `1`-factors `M₀, M₁` on a loopless cubic multigraph `G` induce a complementary
third `1`-factor `Finset.univ \ (M₀ ∪ M₁)` and hence a Berge–Fulkerson `6`-cover. -/
theorem hasBergeFulkersonCover_of_disjoint_oneFactors
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ : Finset E} (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁)
    (hdisj : M₀ ∩ M₁ = ∅) :
    HasBergeFulkersonCover G := by
  let M₂ : Finset E := Finset.univ \ (M₀ ∪ M₁)
  have hnot_both : ∀ e : E, ¬ (e ∈ M₀ ∧ e ∈ M₁) := by
    rintro e ⟨he0, he1⟩
    have hm : e ∈ M₀ ∩ M₁ := Finset.mem_inter.mpr ⟨he0, he1⟩
    rw [hdisj] at hm
    exact Finset.notMem_empty e hm
  have hpart : ∀ e : E,
      (if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0) = 1 := by
    intro e
    have hb := hnot_both e
    dsimp [M₂]
    by_cases he0 : e ∈ M₀ <;> by_cases he1 : e ∈ M₁ <;> simp_all
  have h2 : IsOneFactor G M₂ := by
    intro v
    have hind : ∀ (M : Finset E),
        (incidentEdges G v ∩ M).card = ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) := by
      intro M
      rw [← Finset.sum_filter]
      have hf : (incidentEdges G v).filter (fun e => e ∈ M) = incidentEdges G v ∩ M := by
        ext e; simp
      rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum3 :
        (incidentEdges G v ∩ M₀).card + (incidentEdges G v ∩ M₁).card +
          (incidentEdges G v ∩ M₂).card = (incidentEdges G v).card := by
      rw [hind M₀, hind M₁, hind M₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hc : ∀ e ∈ incidentEdges G v,
          (if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0) = 1 :=
        fun e _ => hpart e
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h0 v, h1 v, card_incidentEdges_of_isLooplessCubic hcubic v] at hsum3
    omega
  exact hasBergeFulkersonCover_of_threeOneFactors h0 h1 h2 hpart

/-- **`B4-2` `3`-Vertex Odd `4`-Cut Lemma**:
in any simple triangle-free loopless cubic graph `G`, every shared edge `e₀ ∈ M₀ ∩ M₁` of two
`1`-factors `M₀, M₁` induces a `3`-vertex subset `T ⊆ V` (`T.card = 3`) across which `G` has `5`
cut edges and `ℋ(M₀, M₁)` has exact cut capacity `4`. -/
theorem b4TwoGadget_oddFourCut
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hsimple : IsSimpleOrientedGraph G) (htri : IsTriangleFreeOrientedGraph G)
    {M₀ M₁ : Finset E} (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁)
    {e₀ : E} (he0 : e₀ ∈ M₀ ∩ M₁) :
    ∃ T : Finset V,
      T.card = 3 ∧
      (cutEdges G T).card = 5 ∧
      ∑ e ∈ cutEdges G T, pairComplementMult M₀ M₁ e = 4 := by
  rcases Finset.mem_inter.mp he0 with ⟨he0_M0, he0_M1⟩
  let u₁ : V := G.src e₀
  let u₂ : V := G.dst e₀
  have he0_inc : e₀ ∈ incidentEdges G u₁ := by
    rw [incidentEdges, Finset.mem_filter]
    exact ⟨Finset.mem_univ e₀, Or.inr rfl⟩
  have hcard_erase : ((incidentEdges G u₁).erase e₀).card = 2 := by
    rw [Finset.card_erase_of_mem he0_inc, card_incidentEdges_of_isLooplessCubic hcubic u₁]
  rcases Finset.card_eq_two.mp hcard_erase with ⟨e₁, e₂, he12_ne, herase_eq⟩
  have he1_mem : e₁ ∈ (incidentEdges G u₁).erase e₀ := by
    rw [herase_eq]; exact Finset.mem_insert_self e₁ {e₂}
  have he2_mem : e₂ ∈ (incidentEdges G u₁).erase e₀ := by
    rw [herase_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  have he1_ne0 : e₁ ≠ e₀ := (Finset.mem_erase.mp he1_mem).1
  have he2_ne0 : e₂ ≠ e₀ := (Finset.mem_erase.mp he2_mem).1
  have he1_inc : e₁ ∈ incidentEdges G u₁ := (Finset.mem_erase.mp he1_mem).2
  have he2_inc : e₂ ∈ incidentEdges G u₁ := (Finset.mem_erase.mp he2_mem).2
  let other : E → V := fun e => if G.src e = u₁ then G.dst e else G.src e
  have hsym_other : ∀ {e : E}, e ∈ incidentEdges G u₁ →
      s(G.src e, G.dst e) = s(u₁, other e) := by
    intro e he
    rw [incidentEdges, Finset.mem_filter] at he
    dsimp [other]
    rcases he.2 with hdst | hsrc
    · have hne : G.src e ≠ u₁ := fun hs => hcubic.1 e (hs.trans hdst.symm)
      split_ifs with h
      · exact False.elim (hne h)
      · rw [hdst, Sym2.eq_swap]
    · split_ifs
      rw [hsrc]
  let x₁ : V := other e₁
  let y₁ : V := other e₂
  have hs0 : s(G.src e₀, G.dst e₀) = s(u₁, u₂) := rfl
  have hs1 : s(G.src e₁, G.dst e₁) = s(u₁, x₁) := hsym_other he1_inc
  have hs2 : s(G.src e₂, G.dst e₂) = s(u₁, y₁) := hsym_other he2_inc
  have hu1_ne_u2 : u₁ ≠ u₂ := hcubic.1 e₀
  have hu1_ne_x1 : u₁ ≠ x₁ := by
    intro heq
    have h := hs1
    rw [← heq] at h
    rcases Sym2.eq_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> exact hcubic.1 e₁ (hA.trans hB.symm)
  have hu1_ne_y1 : u₁ ≠ y₁ := by
    intro heq
    have h := hs2
    rw [← heq] at h
    rcases Sym2.eq_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> exact hcubic.1 e₂ (hA.trans hB.symm)
  have hx1_ne_u2 : x₁ ≠ u₂ := by
    intro heq
    apply he1_ne0
    apply hsimple.2
    rw [hs1, hs0, heq]
  have hy1_ne_u2 : y₁ ≠ u₂ := by
    intro heq
    apply he2_ne0
    apply hsimple.2
    rw [hs2, hs0, heq]
  have hx1_ne_y1 : x₁ ≠ y₁ := by
    intro heq
    apply he12_ne
    apply hsimple.2
    rw [hs1, hs2, heq]
  let T : Finset V := {u₁, x₁, y₁}
  have hT_card : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hx1_ne_y1]
    simp [hu1_ne_x1, hu1_ne_y1]
  have hu2_notMem_T : u₂ ∉ T := by
    simp [T, Ne.symm hu1_ne_u2, Ne.symm hx1_ne_u2, Ne.symm hy1_ne_u2]
  have hinc_u1_eq : incidentEdges G u₁ = {e₀, e₁, e₂} := by
    ext e
    by_cases he : e = e₀
    · subst he; simp [he0_inc]
    · have : e ∈ (incidentEdges G u₁).erase e₀ ↔ e ∈ ({e₁, e₂} : Finset E) := by
        rw [herase_eq]
      rw [Finset.mem_erase] at this
      simpa [he] using this
  -- Exact internal edges of `T`: `{e₁, e₂}`
  have hint_eq : internalEdges G T = {e₁, e₂} := by
    ext e
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsT, hdT⟩
      by_cases hinc : e ∈ incidentEdges G u₁
      · rw [hinc_u1_eq] at hinc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hinc
        rcases hinc with rfl | rfl | rfl
        · exfalso; exact hu2_notMem_T hdT
        · exact Or.inl rfl
        · exact Or.inr rfl
      · -- Neither endpoint is `u₁`, so both endpoints lie in `{x₁, y₁}` (distinct by `hcubic.1 e`)
        exfalso
        have hs_ne : G.src e ≠ u₁ := by
          intro h; apply hinc; rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ e, Or.inr h⟩
        have hd_ne : G.dst e ≠ u₁ := by
          intro h; apply hinc; rw [incidentEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ e, Or.inl h⟩
        have hs_xy : G.src e = x₁ ∨ G.src e = y₁ := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hsT
          rcases hsT with h | h | h
          · exact False.elim (hs_ne h)
          · exact Or.inl h
          · exact Or.inr h
        have hd_xy : G.dst e = x₁ ∨ G.dst e = y₁ := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hdT
          rcases hdT with h | h | h
          · exact False.elim (hd_ne h)
          · exact Or.inl h
          · exact Or.inr h
        have hsym_xy : s(G.src e, G.dst e) = s(x₁, y₁) := by
          rcases hs_xy with hsx | hsy <;> rcases hd_xy with hdx | hdy
          · exact False.elim (hcubic.1 e (hsx.trans hdx.symm))
          · rw [hsx, hdy]
          · rw [hsy, hdx, Sym2.eq_swap]
          · exact False.elim (hcubic.1 e (hsy.trans hdy.symm))
        exact htri u₁ x₁ y₁ hu1_ne_x1 hx1_ne_y1 hu1_ne_y1 ⟨⟨e₁, hs1⟩, ⟨e, hsym_xy⟩, ⟨e₂, hs2⟩⟩
    · intro he_in
      have check_end : ∀ {f : E}, s(G.src f, G.dst f) = s(u₁, other f) → other f ∈ T →
          G.src f ∈ T ∧ G.dst f ∈ T := by
        intro f hsf hoT
        have hu1T : u₁ ∈ T := by simp [T]
        have hs_mem : G.src f ∈ s(u₁, other f) := by rw [← hsf]; exact Sym2.mem_mk_left _ _
        have hd_mem : G.dst f ∈ s(u₁, other f) := by rw [← hsf]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hs_mem with h1 | h2 <;> rcases Sym2.mem_iff.mp hd_mem with h3 | h4
        · exact ⟨h1 ▸ hu1T, h3 ▸ hu1T⟩
        · exact ⟨h1 ▸ hu1T, h4 ▸ hoT⟩
        · exact ⟨h2 ▸ hoT, h3 ▸ hu1T⟩
        · exact ⟨h2 ▸ hoT, h4 ▸ hoT⟩
      rcases he_in with rfl | rfl
      · exact check_end hs1 (by simp [T, x₁])
      · exact check_end hs2 (by simp [T, y₁])
  have hint_card : (internalEdges G T).card = 2 := by
    rw [hint_eq, Finset.card_pair he12_ne]
  have hcut_card : (cutEdges G T).card = 5 := by
    have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic T
    rw [hT_card, hint_card] at h3
    omega
  have hint_disj_M : ∀ {M : Finset E}, IsOneFactor G M → e₀ ∈ M → internalEdges G T ∩ M = ∅ := by
    intro M hM he0M
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro he_int heM
    rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at he_int
    have he_ne0 : e ≠ e₀ := by rcases he_int with rfl | rfl <;> assumption
    have he_inc : e ∈ incidentEdges G u₁ := by
      rcases he_int with rfl | rfl <;> assumption
    have hsub : ({e, e₀} : Finset E) ⊆ incidentEdges G u₁ ∩ M := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf0
      · exact Finset.mem_inter.mpr ⟨he_inc, heM⟩
      · rw [Finset.mem_singleton.mp hf0]; exact Finset.mem_inter.mpr ⟨he0_inc, he0M⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair he_ne0, hM u₁] at hle
    omega
  have hm0_cut : (cutEdges G T ∩ M₀).card = 3 := by
    have h := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hcubic.1 h0 T
    rw [hT_card, hint_disj_M h0 he0_M0, Finset.card_empty] at h
    omega
  have hm1_cut : (cutEdges G T ∩ M₁).card = 3 := by
    have h := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hcubic.1 h1 T
    rw [hT_card, hint_disj_M h1 he0_M1, Finset.card_empty] at h
    omega
  have hpair_cut : ∑ e ∈ cutEdges G T, pairComplementMult M₀ M₁ e = 4 := by
    have h := sum_pairComplementMult_cutEdges_eq G M₀ M₁ T
    rw [hm0_cut, hm1_cut, hcut_card] at h
    omega
  exact ⟨T, hT_card, hcut_card, hpair_cut⟩

/-- **`Theorem H4-NonSingletonOdd6EC-Implies-4Colorable` (Disjointness Form)**:
if `G` is a simple triangle-free loopless cubic graph on `|V| ≥ 6` vertices and `ℋ(M₀, M₁)` has
cut weight `≥ 6` across every non-singleton odd shore (`3 ≤ |S| ≤ |V| - 3`), then `M₀ ∩ M₁ = ∅`. -/
theorem disjoint_of_nonSingletonOddSixEC
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hsimple : IsSimpleOrientedGraph G) (htri : IsTriangleFreeOrientedGraph G)
    (hn6 : 6 ≤ Fintype.card V)
    {M₀ M₁ : Finset E} (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁)
    (hodd6 : ∀ S : Finset V, Odd S.card → 3 ≤ S.card → S.card ≤ Fintype.card V - 3 →
      6 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M₀ M₁ e) :
    M₀ ∩ M₁ = ∅ := by
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e₀, he₀⟩
  obtain ⟨T, hT3, _, hcut4⟩ := b4TwoGadget_oddFourCut hcubic hsimple htri h0 h1 he₀
  have hoddT : Odd T.card := by rw [hT3]; exact ⟨1, rfl⟩
  have hge6 := hodd6 T hoddT (by omega) (by omega)
  omega

/-- **`Theorem H4-NonSingletonOdd6EC-Implies-4Colorable` (`6`-Cover Form)**:
on any simple triangle-free loopless cubic graph `G` with `|V| ≥ 6`, the existence of two
`1`-factors `M₀, M₁` whose pair-complement `ℋ(M₀, M₁)` has no non-singleton odd `≤ 4`-cut
immediately implies `HasBergeFulkersonCover G`. -/
theorem hasBergeFulkersonCover_of_nonSingletonOddSixEC
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hsimple : IsSimpleOrientedGraph G) (htri : IsTriangleFreeOrientedGraph G)
    (hn6 : 6 ≤ Fintype.card V)
    {M₀ M₁ : Finset E} (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁)
    (hodd6 : ∀ S : Finset V, Odd S.card → 3 ≤ S.card → S.card ≤ Fintype.card V - 3 →
      6 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M₀ M₁ e) :
    HasBergeFulkersonCover G :=
  hasBergeFulkersonCover_of_disjoint_oneFactors hcubic h0 h1
    (disjoint_of_nonSingletonOddSixEC hcubic hsimple htri hn6 h0 h1 hodd6)

/-! ### Complementary Pair Cut Table (`Lemma Q4-4EC-Odd4Cut-PairTable`) -/

/-- Exact decomposition of `pairComplementMult (M a) (M b)` in any `4`-packing `M`:
for every partition `{a, b, c, d} = Finset.univ` of `Fin 4`,
`pairComplementMult (M a) (M b) e = (if e ∈ M c then 1 else 0) + (if e ∈ M d then 1 else 0) + quadComplementMult M e`. -/
theorem pairComplementMult_eq_compl_indicators_add_quadComplementMult
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ) (e : E) :
    pairComplementMult (M a) (M b) e =
      (if e ∈ M c then 1 else 0) + (if e ∈ M d then 1 else 0) + quadComplementMult M e := by
  have hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> revert huniv <;> decide
  rcases hnd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hsum4 :
      ∑ i : Fin 4, (if e ∈ M i then 1 else 0) =
        (if e ∈ M a then 1 else 0) + (if e ∈ M b then 1 else 0) +
        (if e ∈ M c then 1 else 0) + (if e ∈ M d then 1 else 0) := by
    rw [← huniv, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
    omega
  have hq := quadComplementMult_add_indicators_eq_two hpack e
  rw [hsum4] at hq
  unfold pairComplementMult
  omega

/-- Exact cut decomposition of `ℋ(M a, M b)` into `M c`, `M d`, and `Z(M)`:
`∑_{e ∈ ∂S} pairComplementMult (M a) (M b) e = |∂S ∩ M c| + |∂S ∩ M d| + ∑_{e ∈ ∂S} quadComplementMult M e`. -/
theorem sum_pairComplementMult_cutEdges_eq_compl_add_quad
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ) (S : Finset V) :
    ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e =
      (cutEdges G S ∩ M c).card + (cutEdges G S ∩ M d).card +
      ∑ e ∈ cutEdges G S, quadComplementMult M e := by
  have hind : ∀ (N : Finset E),
      (cutEdges G S ∩ N).card = ∑ e ∈ cutEdges G S, (if e ∈ N then 1 else 0) := by
    intro N
    rw [← Finset.sum_filter]
    have hf : (cutEdges G S).filter (fun e => e ∈ N) = cutEdges G S ∩ N := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hind (M c), hind (M d), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ =>
    pairComplementMult_eq_compl_indicators_add_quadComplementMult hpack huniv e

/-- **Complementary-Pair Cut Identity (`Lemma Q4-4EC-Odd4Cut-PairTable`)**:
for any `4`-packing `M` and complementary pairs `{a, b} ⊔ {c, d} = Fin 4`,
`|∂_{ℋ_{a,b}}(S)| + |∂_{ℋ_{c,d}}(S)| = 2|∂_G(S)| + |∂_{Z(M)}(S)|`. -/
theorem pairComplement_cut_add_complPair_eq
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ) (S : Finset V) :
    (∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e) +
      (∑ e ∈ cutEdges G S, pairComplementMult (M c) (M d) e) =
      2 * (cutEdges G S).card + ∑ e ∈ cutEdges G S, quadComplementMult M e := by
  have h1 := sum_pairComplementMult_cutEdges_eq G (M c) (M d) S
  have h2 := sum_pairComplementMult_cutEdges_eq_compl_add_quad hpack huniv S
  omega

/-- Across every vertex cut `S` with `5 ≤ (cutEdges G S).card`, two disjoint index pairs `{a, b}`
and `{c, d}` in a `4`-packing `M` on a loopless graph `G` cannot both have `ℋ`-cut weight `≤ 4`;
at least one of them has `ℋ`-cut weight `≥ 6`. -/
theorem exists_ge_six_of_disjoint_pairs_of_five_le_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ)
    {S : Finset V} (hcut5 : 5 ≤ (cutEdges G S).card) :
    6 ≤ ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e ∨
    6 ≤ ∑ e ∈ cutEdges G S, pairComplementMult (M c) (M d) e := by
  have hsum := pairComplement_cut_add_complPair_eq hpack huniv S
  have hev1 := even_sum_pairComplementMult_cutEdges hloop (hpack.1 a) (hpack.1 b) S
  have hev2 := even_sum_pairComplementMult_cutEdges hloop (hpack.1 c) (hpack.1 d) S
  rcases hev1 with ⟨k1, hk1⟩
  rcases hev2 with ⟨k2, hk2⟩
  by_cases hge : 3 ≤ k1
  · exact Or.inl (by omega)
  · refine Or.inr (by omega)

/-! ### Internal Odd-Cycle Trapping on `0`-`Z`-Boundary Odd Cuts & Odd `4`-Cut Obstruction Shores -/

/-- **`Theorem Q4-ZeroQuadCut-TrapsOddCycle`**:
for any `4`-packing `M` of a loopless cubic multigraph `G`, every odd-sized vertex subset `S ⊆ V`
with zero `Z(M)`-boundary (`∑ e ∈ cutEdges G S, quadComplementMult M e = 0`) strictly contains an
odd-sized connected component `K` (`K.supp ⊆ S`) of `subSimpleGraph G hcubic.1 (quadSupportEdges M)`. -/
theorem exists_internal_odd_component_of_odd_card_of_quadCut_eq_zero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {_M : Fin 4 → Finset E}
    {S : Finset V} (hoddS : Odd S.card)
    (hz0 : ∑ e ∈ cutEdges G S, quadComplementMult _M e = 0) :
    ∃ K : (subSimpleGraph G hcubic.1 (quadSupportEdges _M)).ConnectedComponent,
      K.supp ⊆ (S : Set V) ∧ Odd K.supp.ncard := by
  classical
  let SG := subSimpleGraph G hcubic.1 (quadSupportEdges _M)
  -- No edge in `quadSupportEdges _M` crosses `cutEdges G S`
  have hno_cross : ∀ {x y : V}, SG.Adj x y → x ∈ S → y ∈ S := by
    intro x y hadj hxS
    by_contra hy_notS
    rcases hadj with ⟨e, he_supp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have he_cut : e ∈ cutEdges G S :=
        (mem_cutEdges_iff G S e).mpr (Or.inl ⟨h1.symm ▸ hxS, h2.symm ▸ hy_notS⟩)
      have hle := Finset.single_le_sum (f := quadComplementMult _M) (fun _ _ => Nat.zero_le _) he_cut
      have hpos : 0 < quadComplementMult _M e := (Finset.mem_filter.mp he_supp).2
      omega
    · have he_cut : e ∈ cutEdges G S :=
        (mem_cutEdges_iff G S e).mpr (Or.inr ⟨h1.symm ▸ hy_notS, h2.symm ▸ hxS⟩)
      have hle := Finset.single_le_sum (f := quadComplementMult _M) (fun _ _ => Nat.zero_le _) he_cut
      have hpos : 0 < quadComplementMult _M e := (Finset.mem_filter.mp he_supp).2
      omega
  have hcomp_sub : ∀ (K : SG.ConnectedComponent) {x : V}, x ∈ K.supp → x ∈ S →
      K.supp ⊆ (S : Set V) := by
    intro K x hxK hxS y hyK
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxK hyK
    have hreach : SG.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp (hxK.trans hyK.symm)
    rcases hreach with ⟨p⟩
    have hwalk : ∀ {a b : V}, SG.Walk a b → a ∈ S → b ∈ S := by
      intro a b pw haS
      induction pw with
      | nil => exact haS
      | @cons u w _ huw _ ih => exact ih (hno_cross huw haS)
    exact hwalk p hxS
  let compFinset : SG.ConnectedComponent → Finset V := fun K => K.supp.toFinset
  let SComps : Finset SG.ConnectedComponent :=
    Finset.univ.filter (fun K => (compFinset K ∩ S).Nonempty)
  have hK_sub : ∀ K ∈ SComps, compFinset K ⊆ S := by
    intro K hK y hy
    rcases (Finset.mem_filter.mp hK).2 with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxK, hxS⟩
    exact hcomp_sub K (Set.mem_toFinset.mp hxK) hxS (Set.mem_toFinset.mp hy)
  have hdisj_SComps :
      ∀ K₁ ∈ SComps, ∀ K₂ ∈ SComps, K₁ ≠ K₂ → Disjoint (compFinset K₁) (compFinset K₂) := by
    intro K₁ _ K₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent SG hne)
      (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  have hbiUnion_eq_S : SComps.biUnion compFinset = S := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨K, hK, hxK⟩
      exact hK_sub K hK hxK
    · intro hxS
      let Kx := SG.connectedComponentMk x
      have hxKx : x ∈ compFinset Kx := Set.mem_toFinset.mpr (by simp [Kx])
      refine ⟨Kx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_inter.mpr ⟨hxKx, hxS⟩⟩⟩,
        hxKx⟩
  by_contra hno_odd
  push Not at hno_odd
  have hdvd : 2 ∣ S.card := by
    rw [← hbiUnion_eq_S, Finset.card_biUnion hdisj_SComps]
    refine Finset.dvd_sum fun K hK => ?_
    have hsubK : K.supp ⊆ (S : Set V) := by
      intro y hy
      exact hK_sub K hK (Set.mem_toFinset.mpr hy)
    have hnot_odd : ¬ Odd K.supp.ncard := hno_odd K hsubK
    rw [Set.ncard_eq_toFinset_card'] at hnot_odd
    rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
    dsimp [compFinset]
    exact ⟨m, by omega⟩
  rcases hdvd with ⟨m1, hm1⟩
  rcases hoddS with ⟨m2, hm2⟩
  omega

/-- Exterior-contracted shore multigraph `G / Sᶜ` on vertex set `Option {v : V // v ∈ S}` (`some v`
for internal vertices `v ∈ S`, `none` for the contracted exterior `V \ S`) and edge set
`{e : E // e ∈ internalEdges G S ∪ cutEdges G S}`. -/
def shoreQuotientGraph {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    OrientedGraph (Option {v : V // v ∈ S})
      {e : E // e ∈ internalEdges G S ∪ cutEdges G S} where
  src e := if h : G.src e.1 ∈ S then some ⟨G.src e.1, h⟩ else none
  dst e := if h : G.dst e.1 ∈ S then some ⟨G.dst e.1, h⟩ else none

lemma shoreQuotientGraph_loopless
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (S : Finset V) :
    ∀ e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S},
      (shoreQuotientGraph G S).src e ≠ (shoreQuotientGraph G S).dst e := by
  intro e heq
  dsimp [shoreQuotientGraph] at heq
  split_ifs at heq with hs hd1 hd2
  · exact hloop e.1 (congrArg Subtype.val (Option.some.inj heq))
  · rcases Finset.mem_union.mp e.2 with hint | hcut
    · simp only [internalEdges, Finset.mem_filter] at hint
      exact hs hint.2.1
    · rcases (mem_cutEdges_iff G S e.1).mp hcut with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hs h1
      · exact hd2 h2

lemma incidentEdges_shoreQuotientGraph_some
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (v : {v : V // v ∈ S}) :
    incidentEdges (shoreQuotientGraph G S) (some v) =
      Finset.univ.filter (fun e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S} =>
        e.1 ∈ incidentEdges G v.1) := by
  ext e
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [shoreQuotientGraph]
  split_ifs with hd hs hs
  · simp only [Option.some.injEq, Subtype.ext_iff]
  · simp only [Option.some.injEq, Subtype.ext_iff, or_false]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => False.elim (hs (h2 ▸ v.2)))⟩
  · simp only [Option.some.injEq, Subtype.ext_iff, false_or]
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => False.elim (hd (h1 ▸ v.2))) id⟩
  · simp only [or_self, false_iff, not_or]
    exact ⟨fun h => hd (h ▸ v.2), fun h => hs (h ▸ v.2)⟩

lemma incidentEdges_shoreQuotientGraph_none
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    incidentEdges (shoreQuotientGraph G S) none =
      Finset.univ.filter (fun e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S} =>
        e.1 ∈ cutEdges G S) := by
  ext e
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [shoreQuotientGraph]
  rcases Finset.mem_union.mp e.2 with hint | hcut
  · simp only [internalEdges, Finset.mem_filter] at hint
    rcases hint with ⟨_, hs, hd⟩
    have hnot_cut : e.1 ∉ cutEdges G S := by
      intro hc
      rcases (mem_cutEdges_iff G S e.1).mp hc with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hd
      · exact h1 hs
    split_ifs <;> simp [hnot_cut]
  · rcases (mem_cutEdges_iff G S e.1).mp hcut with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · split_ifs; simp [hcut]
    · split_ifs; simp [hcut]

lemma sum_shoreQuotient_filter_eq_sum_base
    {E : Type} [Fintype E] [DecidableEq E]
    (U A : Finset E) (hsub : A ⊆ U) (f : E → ℕ) :
    ∑ e ∈ Finset.univ.filter (fun x : {e : E // e ∈ U} => x.1 ∈ A), f e.1 =
      ∑ e ∈ A, f e := by
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, hsub hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intros; rfl

/-- **`Theorem Q4-Odd4Cut-ObstructionShore-TrapsOddCycle`**:
let `M` be a `4`-packing of a loopless cubic multigraph `G`, `{a, b} ⊔ {c, d} = Fin 4`, and
`S ⊆ V` be an odd-sized vertex subset (`Odd S.card`) across which `ℋ(M a, M b)` has cut weight `4`
(`∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e = 4`).
Then **either**:
1. `S` strictly contains an odd-sized connected component `K` (`K.supp ⊆ S`) of
   `subSimpleGraph G hcubic.1 (quadSupportEdges M)`, **or**
2. `ℋ(M a, M b)` on the exterior-contracted shore graph `shoreQuotientGraph G S` decomposes into
   four `1`-factors `F : Fin 4 → Finset {e : E // e ∈ internalEdges G S ∪ cutEdges G S}` covering
   every edge `e` with multiplicity `pairComplementMult (M a) (M b) e.1`. -/
theorem oddFourCut_shoreFourColorable_or_exists_internal_odd_component
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ)
    {S : Finset V} (hoddS : Odd S.card)
    (hcut4 : ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e = 4) :
    (∃ K : (subSimpleGraph G hcubic.1 (quadSupportEdges M)).ConnectedComponent,
      K.supp ⊆ (S : Set V) ∧ Odd K.supp.ncard) ∨
    (∃ F : Fin 4 → Finset {e : E // e ∈ internalEdges G S ∪ cutEdges G S},
      (∀ i : Fin 4, IsOneFactor (shoreQuotientGraph G S) (F i)) ∧
      (∀ e : {e : E // e ∈ internalEdges G S ∪ cutEdges G S},
        ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ F i)).card =
          pairComplementMult (M a) (M b) e.1)) := by
  classical
  have hdecomp := sum_pairComplementMult_cutEdges_eq_compl_add_quad hpack huniv S
  rw [hcut4] at hdecomp
  have hodd_mc : Odd (cutEdges G S ∩ M c).card :=
    (odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 c) S).mpr hoddS
  have hodd_md : Odd (cutEdges G S ∩ M d).card :=
    (odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 d) S).mpr hoddS
  have hev_z : Even (∑ e ∈ cutEdges G S, quadComplementMult M e) :=
    even_sum_cutEdges_of_twoRegularWeight hcubic.1
      (sum_quadComplementMult_incidentEdges_eq_two hcubic hpack) S
  have hmc_ge1 : 1 ≤ (cutEdges G S ∩ M c).card := hodd_mc.pos
  have hmd_ge1 : 1 ≤ (cutEdges G S ∩ M d).card := hodd_md.pos
  by_cases hz0 : ∑ e ∈ cutEdges G S, quadComplementMult M e = 0
  · exact Or.inl
      (exists_internal_odd_component_of_odd_card_of_quadCut_eq_zero hcubic hoddS hz0)
  · -- Then `∑ e ∈ cutEdges G S, quadComplementMult M e = 2` and `|∂S ∩ M c| = |∂S ∩ M d| = 1`
    rcases hev_z with ⟨kz, hkz⟩
    have hz2 : ∑ e ∈ cutEdges G S, quadComplementMult M e = 2 := by omega
    rcases hodd_mc with ⟨kc, hkc⟩
    rcases hodd_md with ⟨kd, hkd⟩
    have hmc1 : (cutEdges G S ∩ M c).card = 1 := by omega
    have hmd1 : (cutEdges G S ∩ M d).card = 1 := by omega
    by_cases hex_odd :
        ∃ K : (subSimpleGraph G hcubic.1 (quadSupportEdges M)).ConnectedComponent,
          K.supp ⊆ (S : Set V) ∧ Odd K.supp.ncard
    · exact Or.inl hex_odd
    · refine Or.inr ?_
      push Not at hex_odd
      let U_E : Finset E := internalEdges G S ∪ cutEdges G S
      let HS := shoreQuotientGraph G S
      have hHS_loop := shoreQuotientGraph_loopless hcubic.1 S
      let zS : {e : E // e ∈ U_E} → ℕ := fun e => quadComplementMult M e.1
      have hzS_le2 : ∀ e : {e : E // e ∈ U_E}, zS e ≤ 2 :=
        fun e => quadComplementMult_le_two M e.1
      have hinc_sub : ∀ v : {v : V // v ∈ S}, incidentEdges G v.1 ⊆ U_E := by
        intro v e he
        rw [incidentEdges, Finset.mem_filter] at he
        rcases he.2 with hdst | hsrc
        · by_cases hs : G.src e ∈ S
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs, hdst ▸ v.2⟩)
          · exact Finset.mem_union_right _
              ((mem_cutEdges_iff G S e).mpr (Or.inr ⟨hs, hdst ▸ v.2⟩))
        · by_cases hd : G.dst e ∈ S
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hsrc ▸ v.2, hd⟩)
          · exact Finset.mem_union_right _
              ((mem_cutEdges_iff G S e).mpr (Or.inl ⟨hsrc ▸ v.2, hd⟩))
      have hzS_deg : ∀ w : Option {v : V // v ∈ S}, ∑ e ∈ incidentEdges HS w, zS e = 2 := by
        rintro (_ | v)
        · rw [incidentEdges_shoreQuotientGraph_none]
          have h := sum_shoreQuotient_filter_eq_sum_base U_E (cutEdges G S)
            Finset.subset_union_right (quadComplementMult M)
          exact h.trans hz2
        · rw [incidentEdges_shoreQuotientGraph_some]
          have h := sum_shoreQuotient_filter_eq_sum_base U_E (incidentEdges G v.1) (hinc_sub v)
            (quadComplementMult M)
          exact h.trans (sum_quadComplementMult_incidentEdges_eq_two hcubic hpack v.1)
      let SGS := subSimpleGraph HS hHS_loop (Finset.univ.filter (fun e => 0 < zS e))
      let SG := subSimpleGraph G hcubic.1 (quadSupportEdges M)
      -- Every component `KS` of `SGS` not containing `none` maps bijectively onto a component of `SG` inside `S`
      have hnon_none_even : ∀ KS : SGS.ConnectedComponent, none ∉ KS.supp → Even KS.supp.ncard := by
        intro KS hnone_not
        by_cases hKne : KS.supp.Nonempty
        · rcases hKne with ⟨w₀, hw₀⟩
          cases w₀ with
          | none => exact False.elim (hnone_not hw₀)
          | some v₀ =>
            let K0 : SG.ConnectedComponent := SG.connectedComponentMk v₀.1
            -- Show `K0.supp = Subtype.val '' {v : {v // v ∈ S} | some v ∈ KS.supp}`
            have hadj_some_iff : ∀ (u₁ u₂ : {v : V // v ∈ S}),
                SGS.Adj (some u₁) (some u₂) ↔ SG.Adj u₁.1 u₂.1 := by
              intro u₁ u₂
              constructor
              · rintro ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · have hs : G.src e.1 = u₁.1 := by
                    dsimp [HS, shoreQuotientGraph] at h1
                    by_cases h : G.src e.1 ∈ S
                    · simp [h, Subtype.ext_iff] at h1; exact h1
                    · simp [h] at h1
                  have hd : G.dst e.1 = u₂.1 := by
                    dsimp [HS, shoreQuotientGraph] at h2
                    by_cases h : G.dst e.1 ∈ S
                    · simp [h, Subtype.ext_iff] at h2; exact h2
                    · simp [h] at h2
                  exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heF).2⟩,
                    Or.inl ⟨hs, hd⟩⟩
                · have hs : G.src e.1 = u₂.1 := by
                    dsimp [HS, shoreQuotientGraph] at h1
                    by_cases h : G.src e.1 ∈ S
                    · simp [h, Subtype.ext_iff] at h1; exact h1
                    · simp [h] at h1
                  have hd : G.dst e.1 = u₁.1 := by
                    dsimp [HS, shoreQuotientGraph] at h2
                    by_cases h : G.dst e.1 ∈ S
                    · simp [h, Subtype.ext_iff] at h2; exact h2
                    · simp [h] at h2
                  exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heF).2⟩,
                    Or.inr ⟨hs, hd⟩⟩
              · rintro ⟨e, he_supp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · have heU : e ∈ U_E := Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1 ▸ u₁.2, h2 ▸ u₂.2⟩)
                  refine ⟨⟨e, heU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp he_supp).2⟩, Or.inl ⟨?_, ?_⟩⟩
                  · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h1); exact False.elim (h (h1 ▸ u₁.2))
                  · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h2); exact False.elim (h (h2 ▸ u₂.2))
                · have heU : e ∈ U_E := Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1 ▸ u₂.2, h2 ▸ u₁.2⟩)
                  refine ⟨⟨e, heU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp he_supp).2⟩, Or.inr ⟨?_, ?_⟩⟩
                  · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h1); exact False.elim (h (h1 ▸ u₂.2))
                  · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h2); exact False.elim (h (h2 ▸ u₁.2))
            -- Walk inside `KS.supp` never visits `none`, so projects to `SG`, and conversely any `SG`-step from `u ∈ S` with `some u ∈ KS.supp` cannot exit `S` (exiting `S` would step to `none ∈ KS.supp`!)
            have hstep_in_S : ∀ {u : {v : V // v ∈ S}} {y : V},
                some u ∈ KS.supp → SG.Adj u.1 y → ∃ uy : {v : V // v ∈ S}, uy.1 = y ∧ some uy ∈ KS.supp := by
              intro u y huKS hadj
              by_cases hyS : y ∈ S
              · refine ⟨⟨y, hyS⟩, rfl, ?_⟩
                have hadjS : SGS.Adj (some u) (some ⟨y, hyS⟩) := (hadj_some_iff u ⟨y, hyS⟩).mpr hadj
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huKS ⊢
                rw [← huKS]
                exact SimpleGraph.ConnectedComponent.eq.mpr hadjS.symm.reachable
              · exfalso
                apply hnone_not
                rcases hadj with ⟨e, he_supp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · have heU : e ∈ U_E := Finset.mem_union_right _
                    ((mem_cutEdges_iff G S e).mpr (Or.inl ⟨h1 ▸ u.2, h2 ▸ hyS⟩))
                  have hadj_none : SGS.Adj (some u) none := by
                    refine ⟨⟨e, heU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Finset.mem_filter.mp he_supp).2⟩, Or.inl ⟨?_, ?_⟩⟩
                    · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h1); exact False.elim (h (h1 ▸ u.2))
                    · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact False.elim (hyS (h2 ▸ h)); rfl
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huKS ⊢
                  rw [← huKS]
                  exact SimpleGraph.ConnectedComponent.eq.mpr hadj_none.symm.reachable
                · have heU : e ∈ U_E := Finset.mem_union_right _
                    ((mem_cutEdges_iff G S e).mpr (Or.inr ⟨h1 ▸ hyS, h2 ▸ u.2⟩))
                  have hadj_none : SGS.Adj (some u) none := by
                    refine ⟨⟨e, heU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Finset.mem_filter.mp he_supp).2⟩, Or.inr ⟨?_, ?_⟩⟩
                    · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact False.elim (hyS (h1 ▸ h)); rfl
                    · dsimp [HS, shoreQuotientGraph]; split_ifs with h; exact congrArg some (Subtype.ext h2); exact False.elim (h (h2 ▸ u.2))
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huKS ⊢
                  rw [← huKS]
                  exact SimpleGraph.ConnectedComponent.eq.mpr hadj_none.symm.reachable
            have hwalk_to_KS : ∀ {x y : V}, SG.Walk x y →
                (∃ ux : {v : V // v ∈ S}, ux.1 = x ∧ some ux ∈ KS.supp) →
                (∃ uy : {v : V // v ∈ S}, uy.1 = y ∧ some uy ∈ KS.supp) := by
              intro x y pw hex
              induction pw with
              | nil => exact hex
              | @cons p q _ hpq _ ih =>
                rcases hex with ⟨up, hup, hupKS⟩
                rw [← hup] at hpq
                exact ih (hstep_in_S hupKS hpq)
            have hK0_sub_S : K0.supp ⊆ (S : Set V) := by
              intro y hy
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
              rcases SimpleGraph.ConnectedComponent.eq.mp hy.symm with ⟨pw⟩
              rcases hwalk_to_KS pw ⟨v₀, rfl, hw₀⟩ with ⟨uy, huy, _⟩
              rw [← huy]; exact uy.2
            have hK0_even : Even K0.supp.ncard :=
              Nat.not_odd_iff_even.mp (hex_odd K0 hK0_sub_S)
            -- Bijection between `KS.supp.toFinset` and `K0.supp.toFinset`
            have hwalk_from_KS :
                ∀ {w₁ w₂ : Option {v : V // v ∈ S}}, SGS.Walk w₁ w₂ →
                  w₁ ∈ KS.supp → ∀ (u₁ u₂ : {v : V // v ∈ S}),
                    w₁ = some u₁ → w₂ = some u₂ → SG.Reachable u₁.1 u₂.1 := by
              intro w₁ w₂ pw hw1
              induction pw with
              | nil =>
                intro u₁ u₂ h1 h2
                have heq : u₁ = u₂ := Option.some.inj (h1.symm.trans h2)
                rw [heq]
              | @cons p q r hpq _ ih =>
                intro u₁ u₂ hp hr
                have hqKS : q ∈ KS.supp := by
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw1 ⊢
                  rw [← hw1]; exact SimpleGraph.ConnectedComponent.eq.mpr hpq.symm.reachable
                cases q with
                | none => exact False.elim (hnone_not hqKS)
                | some uq =>
                  subst hp
                  have hadjSG : SG.Adj u₁.1 uq.1 := (hadj_some_iff u₁ uq).mp hpq
                  exact hadjSG.reachable.trans (ih hqKS uq u₂ rfl hr)
            have hcard_eq : KS.supp.toFinset.card = K0.supp.toFinset.card := by
              refine Finset.card_bij
                (fun w hw => match w with
                  | some u => u.1
                  | none => v₀.1) ?_ ?_ ?_
              · intro w hw
                have hwKS : w ∈ KS.supp := Set.mem_toFinset.mp hw
                cases w with
                | none => exact False.elim (hnone_not hwKS)
                | some u =>
                  dsimp
                  rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
                  have hreachS : SGS.Reachable (some v₀) (some u) := by
                    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw₀ hwKS
                    exact SimpleGraph.ConnectedComponent.eq.mp (hw₀.trans hwKS.symm)
                  rcases hreachS with ⟨pw⟩
                  exact SimpleGraph.ConnectedComponent.eq.mpr (hwalk_from_KS pw hw₀ v₀ u rfl rfl).symm
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw1 : w₁ ∈ KS.supp := Set.mem_toFinset.mp hw₁
                have hw2 : w₂ ∈ KS.supp := Set.mem_toFinset.mp hw₂
                cases w₁ with
                | none => exact False.elim (hnone_not hw1)
                | some u₁ =>
                  cases w₂ with
                  | none => exact False.elim (hnone_not hw2)
                  | some u₂ =>
                    dsimp at heq
                    exact congrArg some (Subtype.ext heq)
              · intro y hy
                have hyK0 : y ∈ K0.supp := Set.mem_toFinset.mp hy
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hyK0
                rcases SimpleGraph.ConnectedComponent.eq.mp hyK0.symm with ⟨pw⟩
                rcases hwalk_to_KS pw ⟨v₀, rfl, hw₀⟩ with ⟨uy, huy, huyKS⟩
                exact ⟨some uy, Set.mem_toFinset.mpr huyKS, huy⟩
            rw [Set.ncard_eq_toFinset_card'] at hK0_even ⊢
            rw [hcard_eq]
            exact hK0_even
        · rw [Set.not_nonempty_iff_eq_empty.mp hKne, Set.ncard_empty]
          exact Even.zero
      -- Now deduce `Even KS.supp.ncard` for ALL `KS : SGS.ConnectedComponent` (including `K_none`!)
      have hall_SGS_even : ∀ KS : SGS.ConnectedComponent, Even KS.supp.ncard := by
        intro KS
        by_cases hnone : none ∈ KS.supp
        · have hKnone_eq : KS = SGS.connectedComponentMk none :=
            ((SimpleGraph.ConnectedComponent.mem_supp_iff KS none).mp hnone).symm
          let Rest : Finset SGS.ConnectedComponent := Finset.univ.erase KS
          have hdisj_all :
              ∀ K₁ ∈ (Finset.univ : Finset SGS.ConnectedComponent),
              ∀ K₂ ∈ (Finset.univ : Finset SGS.ConnectedComponent),
                K₁ ≠ K₂ → Disjoint K₁.supp.toFinset K₂.supp.toFinset := by
            intro K₁ _ K₂ _ hne
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact Set.disjoint_left.mp
              (SimpleGraph.pairwise_disjoint_supp_connectedComponent SGS hne)
              (Set.mem_toFinset.mp hw1) (Set.mem_toFinset.mp hw2)
          have hpart_W :
              (Finset.univ : Finset SGS.ConnectedComponent).biUnion (fun K => K.supp.toFinset) =
                Finset.univ := by
            ext w
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            exact ⟨SGS.connectedComponentMk w, Set.mem_toFinset.mpr (by simp)⟩
          have htot_card :
              Fintype.card (Option {v : V // v ∈ S}) =
                KS.supp.toFinset.card + ∑ K ∈ Rest, K.supp.toFinset.card := by
            rw [← Finset.card_univ, ← hpart_W, Finset.card_biUnion hdisj_all,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ KS)]
          have hdvd_rest : 2 ∣ ∑ K ∈ Rest, K.supp.toFinset.card := by
            refine Finset.dvd_sum fun K hK => ?_
            have hKne : K ≠ KS := (Finset.mem_erase.mp hK).1
            have hn_not : none ∉ K.supp := by
              intro hn
              apply hKne
              rw [hKnone_eq, (SimpleGraph.ConnectedComponent.mem_supp_iff K none).mp hn]
            have hev := hnon_none_even K hn_not
            rw [Set.ncard_eq_toFinset_card'] at hev
            rcases hev with ⟨m, hm⟩
            exact ⟨m, by omega⟩
          have hw_card : Fintype.card (Option {v : V // v ∈ S}) = S.card + 1 := by
            rw [Fintype.card_option, Fintype.card_coe]
          rw [hw_card] at htot_card
          rcases hoddS with ⟨ms, hms⟩
          rcases hdvd_rest with ⟨mr, hmr⟩
          rw [Set.ncard_eq_toFinset_card']
          exact ⟨ms + 1 - mr, by omega⟩
        · exact hnon_none_even KS hnone
      -- Apply `exists_two_oneFactors_of_twoRegularWeight_of_even_components` on `HS`!
      obtain ⟨N₀, N₁, hN0, hN1, hsumN⟩ :=
        exists_two_oneFactors_of_twoRegularWeight_of_even_components hHS_loop hzS_le2 hzS_deg
          hall_SGS_even
      let Fc : Finset {e : E // e ∈ U_E} := Finset.univ.filter (fun e => e.1 ∈ M c)
      let Fd : Finset {e : E // e ∈ U_E} := Finset.univ.filter (fun e => e.1 ∈ M d)
      have hone_restrict : ∀ {N : Finset E}, IsOneFactor G N → (cutEdges G S ∩ N).card = 1 →
          IsOneFactor HS (Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ N)) := by
        intro N hN hcut1 w
        have hind_sub : ∀ (A : Finset E) (hsub : A ⊆ U_E),
            (Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ A) ∩
              Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ N)).card =
            (A ∩ N).card := by
          intro A hsub
          have heq :
              Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ A) ∩
                Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ N) =
              Finset.univ.filter (fun e : {e : E // e ∈ U_E} => e.1 ∈ A ∩ N) := by
            ext e; simp
          rw [heq]
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; exact (Finset.mem_filter.mp he).2
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro b hb
            exact ⟨⟨b, hsub (Finset.mem_inter.mp hb).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        cases w with
        | none =>
          rw [incidentEdges_shoreQuotientGraph_none,
            hind_sub (cutEdges G S) Finset.subset_union_right, hcut1]
        | some v =>
          rw [incidentEdges_shoreQuotientGraph_some,
            hind_sub (incidentEdges G v.1) (hinc_sub v), hN v.1]
      have hFc : IsOneFactor HS Fc := hone_restrict (hpack.1 c) hmc1
      have hFd : IsOneFactor HS Fd := hone_restrict (hpack.1 d) hmd1
      let F4 : Fin 4 → Finset {e : E // e ∈ U_E} := ![Fc, Fd, N₀, N₁]
      refine ⟨F4, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hFc
        · exact hFd
        · exact hN0
        · exact hN1
      · intro e
        have hcard :
            ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ F4 i)).card =
              ∑ i : Fin 4, (if e ∈ F4 i then 1 else 0) := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hcard, Fin.sum_univ_four]
        have hp := pairComplementMult_eq_compl_indicators_add_quadComplementMult hpack huniv e.1
        have hn := hsumN e
        have hfc_iff : (if e ∈ Fc then 1 else 0) = (if e.1 ∈ M c then 1 else 0) := by
          simp [Fc]
        have hfd_iff : (if e ∈ Fd then 1 else 0) = (if e.1 ∈ M d then 1 else 0) := by
          simp [Fd]
        change (if e ∈ Fc then 1 else 0) + (if e ∈ Fd then 1 else 0) +
          (if e ∈ N₀ then 1 else 0) + (if e ∈ N₁ then 1 else 0) =
          pairComplementMult (M a) (M b) e.1
        dsimp [zS] at hn
        omega

end TruthMines.BergeFulkersonConjecture
