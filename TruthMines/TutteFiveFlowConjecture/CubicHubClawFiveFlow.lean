import TruthMines.TutteFiveFlowConjecture.CubicHubClawSetup

/-!
# Isolated Monochromatic Cyclic Kempe Arms Around a `K_{1,3}` Hub-Claw

Proves `isolated_hubClaw_arm_properties`: for an isolated `(a, c*)`-Kempe arm `K` at a hub leaf `x`
avoiding the remaining two hub leaves `y, z` of a `K_{1,3}` hub-claw Klein-four circulation `φ`,
`K` avoids the hub `h`, contains a cycle (`ContainsCycleIn G K`), has odd vertex and cut
cardinalities, and has monochromatic boundary `cutEdges G K \ {ex} ⊆ colorEdges φ (a + c*)`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma klein_fourth_color :
    ∀ a cStar x : ZMod 2 × ZMod 2,
      a ≠ 0 → cStar ≠ 0 → a ≠ cStar →
      x ≠ 0 → x ≠ a → x ≠ cStar → x = a + cStar := by decide

/-- Analyzes a single isolated `(a, c*)`-Kempe arm `K = compOf G (kempeEdges φ a c*) x`
at a hub leaf `x` (partner color `a`, spoke `ex` to `h`) that avoids the other two hub leaves
`y, z`. -/
lemma isolated_hubClaw_arm_properties
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {ex ey ez : E} {x y z : V}
    (hc : IsHubClawZero G φ h ex ey ez x y z)
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hx_col : HasPartnerColor G φ x a)
    (hy_not : y ∉ compOf G (kempeEdges φ a cStar) x)
    (hz_not : z ∉ compOf G (kempeEdges φ a cStar) x) :
    let H := kempeEdges φ a cStar
    let K := compOf G H x
    let b := a + cStar
    h ∉ K ∧
    ContainsCycleIn G K ∧
    Odd K.card ∧
    Odd (cutEdges G K).card ∧
    ex ∈ cutEdges G K ∧
    cutEdges G K \ {ex} ⊆ colorEdges φ b := by
  dsimp only
  set H := kempeEdges φ a cStar
  set K := compOf G H x
  set b := a + cStar
  rcases hc.hub_ne_leaves hcubic.1 with ⟨hhx, _, _⟩
  rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨hzx, _, _⟩
  have hx1_card : (incidentEdges G x ∩ zeroEdges φ).card = 1 := by rw [hzx]; simp
  have hx_in_K : x ∈ K := mem_compOf_self G H x
  -- `h` has degree `0` in `H`, so `h ∉ K` since `h ≠ x`.
  have hh_not : h ∉ K := by
    intro hhK
    rw [mem_compOf_iff] at hhK
    rcases Relation.ReflTransGen.cases_tail hhK with rfl | ⟨_, _, hadj⟩
    · exact hhx.symm rfl
    · rcases hadj with ⟨e, heH, hdir⟩
      have hinc_h : e ∈ incidentEdges G h := by
        rw [incidentEdges, Finset.mem_filter]
        rcases hdir with ⟨_, hd⟩ | ⟨hs, _⟩
        · exact ⟨Finset.mem_univ e, Or.inl hd⟩
        · exact ⟨Finset.mem_univ e, Or.inr hs⟩
      rw [← hc.zero_eq] at hinc_h
      have he0 : φ e = 0 := (Finset.mem_filter.mp hinc_h).2
      rcases (Finset.mem_filter.mp heH).2 with hca | hcb
      · exact ha (hca.symm.trans he0)
      · exact hcs (hcb.symm.trans he0)
  -- Every vertex `v ∈ K \ {x}` lies outside `{h, x, y, z} = edgeEndpoints G (zeroEdges φ)`.
  have hv_not_D : ∀ v ∈ K, v ≠ x → v ∉ edgeEndpoints G (zeroEdges φ) := by
    intro v hvK hvx
    rw [hc.edgeEndpoints_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hh_not hvK
    · exact hvx rfl
    · exact hy_not hvK
    · exact hz_not hvK
  -- Every vertex `v ∈ K` has `(incidentEdges G v ∩ H).card = 2`.
  have hdegH_two : ∀ v ∈ K, (incidentEdges G v ∩ H).card = 2 := by
    intro v hvK
    by_cases hvx : v = x
    · subst hvx
      have hc0 : (incidentEdges G v ∩ colorEdges φ cStar).card = 0 :=
        card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hx1_card hx_col hcs hacs.symm
      have heq : incidentEdges G v ∩ H =
          (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ colorEdges φ cStar) := by
        ext e; simp [H, kempeEdges, colorEdges, and_or_left]
      have hdisj : Disjoint (incidentEdges G v ∩ colorEdges φ a)
          (incidentEdges G v ∩ colorEdges φ cStar) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      rw [heq, Finset.card_union_of_disjoint hdisj, hx_col.2, hc0]
    · have hnotD := hv_not_D v hvK hvx
      have ha1 := card_incident_colorEdges_of_notMem_zero hcubic hφ ha hnotD
      have hcs1 := card_incident_colorEdges_of_notMem_zero hcubic hφ hcs hnotD
      have heq : incidentEdges G v ∩ H =
          (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ colorEdges φ cStar) := by
        ext e; simp [H, kempeEdges, colorEdges, and_or_left]
      have hdisj : Disjoint (incidentEdges G v ∩ colorEdges φ a)
          (incidentEdges G v ∩ colorEdges φ cStar) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      rw [heq, Finset.card_union_of_disjoint hdisj, ha1, hcs1]
  -- `K` is closed under `H`-edges, so `cutEdges G K ∩ H = ∅`.
  have hK_mem_fc : K ∈ factorComponents G H :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hcutH_empty : cutEdges G K ∩ H = ∅ :=
    cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H hK_mem_fc
  -- Handshaking on `H` inside `K` gives `ContainsCycleIn G K`.
  have hcycK : ContainsCycleIn G K := by
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 H K
    rw [hcutH_empty, Finset.card_empty, add_zero,
      Finset.sum_congr rfl hdegH_two, Finset.sum_const, smul_eq_mul, mul_comm] at hdeg
    have hle : K.card ≤ (internalEdges G K).card := by
      have hint_eq : (internalEdges G K ∩ H).card = K.card := by omega
      rw [← hint_eq]
      exact Finset.card_le_card Finset.inter_subset_left
    exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 ⟨x, hx_in_K⟩ hle).choose_spec.2.2.2
  -- Handshaking on `colorEdges φ cStar ⊆ H` inside `K` gives `Odd K.card` and `Odd (cutEdges G K).card`.
  have hoddK : Odd K.card := by
    let Ccs := colorEdges φ cStar
    have hsub_cs : Ccs ⊆ H := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp he).2⟩
    have hcut_cs : (cutEdges G K ∩ Ccs).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.subset_empty, ← hcutH_empty]
      exact Finset.inter_subset_inter_left hsub_cs
    have hdeg_cs := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 Ccs K
    rw [hcut_cs, add_zero] at hdeg_cs
    have hx_cs0 : (incidentEdges G x ∩ Ccs).card = 0 :=
      card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hx1_card hx_col hcs hacs.symm
    have hother_cs1 : ∀ v ∈ K.erase x, (incidentEdges G v ∩ Ccs).card = 1 := by
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvx, hvK⟩
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hcs (hv_not_D v hvK hvx)
    have hsum_cs : ∑ v ∈ K, (incidentEdges G v ∩ Ccs).card = (K.erase x).card := by
      rw [← Finset.add_sum_erase K _ hx_in_K, hx_cs0, zero_add,
        Finset.sum_congr rfl hother_cs1, Finset.sum_const, smul_eq_mul, mul_one]
    have her : (K.erase x).card + 1 = K.card := Finset.card_erase_add_one hx_in_K
    refine ⟨(internalEdges G K ∩ Ccs).card, ?_⟩
    omega
  have hoddCut : Odd (cutEdges G K).card :=
    (odd_cutEdges_iff_odd_card_of_isLooplessCubic hcubic K).mpr hoddK
  -- `ex ∈ cutEdges G K` because `{G.src ex, G.dst ex} = {h, x}`, `x ∈ K`, `h ∉ K`.
  have hex_cut : ex ∈ cutEdges G K := by
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut]
    have hmx : x ∈ ({G.src ex, G.dst ex} : Finset V) := by rw [hc.ep1]; simp
    have hmh : h ∈ ({G.src ex, G.dst ex} : Finset V) := by rw [hc.ep1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmx hmh
    rcases hmx with rfl | rfl <;> rcases hmh with h1 | h2
    · exact False.elim (hhx h1)
    · exact Or.inl ⟨hx_in_K, h2.symm ▸ hh_not⟩
    · exact Or.inr ⟨h1.symm ▸ hh_not, hx_in_K⟩
    · exact False.elim (hhx h2)
  -- Every other cut edge in `cutEdges G K \ {ex}` has color `b = a + cStar`!
  have hmono_b : cutEdges G K \ {ex} ⊆ colorEdges φ b := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he_cut, he_ne_ex⟩
    rw [Finset.mem_singleton] at he_ne_ex
    have he_notH : e ∉ H := fun hm =>
      Finset.notMem_empty e (hcutH_empty ▸ Finset.mem_inter.mpr ⟨he_cut, hm⟩)
    -- Pick the endpoint `v ∈ K` of `e`.
    have hex_v : ∃ v ∈ K, e ∈ incidentEdges G v := by
      rcases (mem_cutEdges_iff G K e).mp he_cut with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩
      · exact ⟨G.dst e, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
    rcases hex_v with ⟨v, hvK, hinc_v⟩
    have hnot_a : φ e ≠ a := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hcol⟩)
    have hnot_cs : φ e ≠ cStar := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hcol⟩)
    have hnot_zero : φ e ≠ 0 := by
      intro hz0
      have heZ : e ∈ incidentEdges G v ∩ zeroEdges φ :=
        Finset.mem_inter.mpr ⟨hinc_v, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hz0⟩⟩
      by_cases hvx : v = x
      · subst hvx
        rw [hzx, Finset.mem_singleton] at heZ
        exact he_ne_ex heZ
      · exact hv_not_D v hvK hvx ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e, heZ⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, klein_fourth_color a cStar (φ e) ha hcs hacs hnot_zero hnot_a hnot_cs⟩
  exact ⟨hh_not, hcycK, hoddK, hoddCut, hex_cut, hmono_b⟩

end TruthMines.TutteFiveFlowConjecture
