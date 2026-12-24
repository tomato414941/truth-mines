module

public import TruthMines.Results.FranklDualRankThree.HypergraphAnchors
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic

/-!
# Locked-Vertex Witness Charging and Rare-Edge Existence on `T₁` Rank-`≤ 3` Hypergraphs

Proves that every `T₁` hypergraph `(V, E)` of rank at most `3` admits an edge `e ∈ E` contained in
at most half of `U = unionClosure E`:

* at each vertex `i ∈ V`, fix two incident anchor edges `(e₁ i, e₂ i)` from `exists_good_anchors`,
  giving local witness budget `2 * (2 - activeCount i X)` whenever `i ∈ X`;
* when `|commonLink V E X i| = 2`, `activeCount i X = 1`, and `i` is the sole witness of a locked
  vertex `j ∈ commonLink V E X i`, supplement the `1`-unit local payment with `1` unit via the
  injection `((X, j), slot) ↦ (((X.erase i).erase j), slot) ∈ blockedSet U i × {false, true}`;
* every locked pair `(X, j)` (`j ∈ X`, `X.erase j ∉ U`) receives at least `2` units, and summing
  across `X ∈ U` and `i ∈ V` against `lockSet_card_add_total` cancels both `∑ |blockedSet U i|` and
  `2 ∑ |inSet U i|`, yielding
  `∑_{i ∈ V} (|{X ∈ U : e₁ i ⊆ X}| + |{X ∈ U : e₂ i ⊆ X}|) ≤ |V| * |U|`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FranklDualRankThree

open Finset

/-- Every `T₁` hypergraph `(V, E)` of rank at most `3` has an edge `e ∈ E` contained in at most half
of the edge-unions `unionClosure E`. -/
theorem exists_rare_edge_of_t1_rank_three {β : Type*} [DecidableEq β]
    (V : Finset β) (E : Finset (Finset β)) (hH : IsT1RankThreeHypergraph V E) :
    ∃ e ∈ E, 2 * ((unionClosure E).filter fun X => e ⊆ X).card ≤ (unionClosure E).card := by
  classical
  let U : Finset (Finset β) := unionClosure E
  let e₁ (i : β) : Finset β :=
    if hi : i ∈ V then Classical.choose (exists_good_anchors hH hi) else ∅
  let e₂ (i : β) : Finset β :=
    if hi : i ∈ V then
      Classical.choose (Classical.choose_spec (exists_good_anchors hH hi))
    else ∅
  have h_anchors :
      ∀ i ∈ V,
        e₁ i ∈ E ∧ i ∈ e₁ i ∧ e₂ i ∈ E ∧ i ∈ e₂ i ∧
        (∀ X ∈ U, e₁ i ⊆ X → e₂ i ⊆ X → commonLink V E X i = ∅) := by
    intro i hi
    have hspec :=
      Classical.choose_spec (Classical.choose_spec (exists_good_anchors hH hi))
    simpa [e₁, e₂, hi, U] using hspec
  let anchor (i : β) (slot : Bool) : Finset β := if slot then e₂ i else e₁ i
  have h_anchor_mem : ∀ i ∈ V, ∀ slot : Bool, anchor i slot ∈ E ∧ i ∈ anchor i slot := by
    intro i hi slot
    have ha := h_anchors i hi
    cases slot
    · exact ⟨ha.1, ha.2.1⟩
    · exact ⟨ha.2.2.1, ha.2.2.2.1⟩
  let activeCount (i : β) (X : Finset β) : ℕ :=
    (if e₁ i ⊆ X then 1 else 0) + (if e₂ i ⊆ X then 1 else 0)
  have h_activeCount_le2 : ∀ (i : β) (X : Finset β), activeCount i X ≤ 2 := by
    intro i X
    dsimp [activeCount]
    split_ifs <;> omega
  have h_activeCount_le1_of_nonempty :
      ∀ i ∈ V, ∀ X ∈ U, (commonLink V E X i).Nonempty → activeCount i X ≤ 1 := by
    intro i hi X hX hne
    dsimp [activeCount]
    by_cases h1 : e₁ i ⊆ X <;> by_cases h2 : e₂ i ⊆ X
    · have hempty := (h_anchors i hi).2.2.2.2 X hX h1 h2
      rw [hempty] at hne
      exact False.elim (not_nonempty_empty hne)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  let IsSoleClaim (i : β) (X : Finset β) (j : β) (slot : Bool) : Prop :=
    i ∈ X ∧
      (commonLink V E X i).card = 2 ∧
      j ∈ commonLink V E X i ∧
      (∀ i' ∈ X, j ∈ commonLink V E X i' → i' = i) ∧
      activeCount i X = 1 ∧
      anchor i slot ⊆ X
  let claims (i : β) : Finset ((Finset β × β) × Bool) :=
    ((U ×ˢ V) ×ˢ (univ : Finset Bool)).filter fun p =>
      p.1.2 ∈ p.1.1 ∧ IsSoleClaim i p.1.1 p.1.2 p.2
  have h_claims_le : ∀ i ∈ V, (claims i).card ≤ 2 * (blockedSet U i).card := by
    intro i hiV
    let Φ : (Finset β × β) × Bool → Finset β × Bool :=
      fun p => ((p.1.1.erase i).erase p.1.2, p.2)
    have hΦ_maps :
        ∀ p ∈ claims i, Φ p ∈ (blockedSet U i) ×ˢ (univ : Finset Bool) := by
      intro p hp
      rcases p with ⟨⟨X, j⟩, slot⟩
      have hp_f := mem_filter.mp hp
      have hXU : X ∈ U := (mem_product.mp (mem_product.mp hp_f.1).1).1
      have hjV : j ∈ V := (mem_product.mp (mem_product.mp hp_f.1).1).2
      have hjX : j ∈ X := hp_f.2.1
      rcases hp_f.2.2 with ⟨hiX, hcard2, hj_link, hsole, _hact1, hslot_sub⟩
      have hji : j ≠ i := (mem_filter.mp hj_link).2.1
      have hanc := h_anchor_mem i hiV slot
      have hanc_act : anchor i slot ∈ activeEdges E X i :=
        mem_filter.mpr ⟨hanc.1, hanc.2, hslot_sub⟩
      have hanc_eq : anchor i slot = insert i (commonLink V E X i) :=
        activeEdge_eq_of_commonLink_card_two hH hcard2 hanc_act
      let Y : Finset β := (X.erase i).erase j
      have hi_not_Y : i ∉ Y := fun hm => (notMem_erase i X) (mem_of_mem_erase hm)
      have hYU : Y ∈ U := by
        refine mem_unionClosure_of_covered ?_
        intro v hvY
        have hvj : v ≠ j := (mem_erase.mp hvY).1
        have hvi : v ≠ i := (mem_erase.mp (mem_erase.mp hvY).2).1
        have hvX : v ∈ X := (mem_erase.mp (mem_erase.mp hvY).2).2
        have hj_not_v : j ∉ commonLink V E X v := fun hjv => hvi (hsole v hvX hjv)
        have hex : ∃ e' ∈ activeEdges E X v, j ∉ e' := by
          by_contra! hall
          exact hj_not_v (mem_filter.mpr ⟨hjV, hvj.symm, hall⟩)
        rcases hex with ⟨e', he'_act, hj_not_e'⟩
        have he'E : e' ∈ E := (mem_filter.mp he'_act).1
        have hve' : v ∈ e' := (mem_filter.mp he'_act).2.1
        have he'X : e' ⊆ X := (mem_filter.mp he'_act).2.2
        have hi_not_e' : i ∉ e' := by
          intro hie'
          have he'_i : e' ∈ activeEdges E X i := mem_filter.mpr ⟨he'E, hie', he'X⟩
          have he'_eq := activeEdge_eq_of_commonLink_card_two hH hcard2 he'_i
          exact hj_not_e' (by rw [he'_eq]; exact mem_insert_of_mem hj_link)
        refine ⟨e', he'E, hve', ?_⟩
        intro u hue'
        exact mem_erase.mpr
          ⟨fun huj => hj_not_e' (huj ▸ hue'),
            mem_erase.mpr ⟨fun hui => hi_not_e' (hui ▸ hue'), he'X hue'⟩⟩
      have hins_eq : insert i Y = X.erase j := by
        ext u
        by_cases hui : u = i
        · subst hui
          simp [Y, hji.symm, hiX]
        · simp [Y, hui]
      have hins_not_U : insert i Y ∉ U := by
        rw [hins_eq]
        intro herU
        have hi_er : i ∈ X.erase j := mem_erase.mpr ⟨hji.symm, hiX⟩
        rcases activeEdges_nonempty herU hi_er with ⟨e', he'_er⟩
        have he'E : e' ∈ E := (mem_filter.mp he'_er).1
        have hie' : i ∈ e' := (mem_filter.mp he'_er).2.1
        have he'_sub_er : e' ⊆ X.erase j := (mem_filter.mp he'_er).2.2
        have he'_act : e' ∈ activeEdges E X i :=
          mem_filter.mpr ⟨he'E, hie', Subset.trans he'_sub_er (erase_subset j X)⟩
        have he'_eq := activeEdge_eq_of_commonLink_card_two hH hcard2 he'_act
        have hj_in_er : j ∈ X.erase j :=
          he'_sub_er (by rw [he'_eq]; exact mem_insert_of_mem hj_link)
        exact notMem_erase j X hj_in_er
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hYU, hi_not_Y, hins_not_U⟩, mem_univ slot⟩
    have hΦ_inj :
        ∀ p₁ ∈ claims i, ∀ p₂ ∈ claims i, Φ p₁ = Φ p₂ → p₁ = p₂ := by
      have hrec :
          ∀ p ∈ claims i,
            (Φ p).1 ∪ anchor i (Φ p).2 = p.1.1 ∧
            anchor i (Φ p).2 \ insert i (Φ p).1 = {p.1.2} := by
        intro p hp
        rcases p with ⟨⟨X, j⟩, slot⟩
        have hp_f := mem_filter.mp hp
        have hjX : j ∈ X := hp_f.2.1
        rcases hp_f.2.2 with ⟨hiX, hcard2, hj_link, _hsole, _hact1, hslot_sub⟩
        have hji : j ≠ i := (mem_filter.mp hj_link).2.1
        have hanc := h_anchor_mem i hiV slot
        have hanc_act : anchor i slot ∈ activeEdges E X i :=
          mem_filter.mpr ⟨hanc.1, hanc.2, hslot_sub⟩
        have hanc_eq : anchor i slot = insert i (commonLink V E X i) :=
          activeEdge_eq_of_commonLink_card_two hH hcard2 hanc_act
        have hj_anc : j ∈ anchor i slot := by
          rw [hanc_eq]
          exact mem_insert_of_mem hj_link
        dsimp [Φ]
        constructor
        · ext u
          simp only [mem_union, mem_erase]
          constructor
          · rintro (⟨_, _, huX⟩ | hu_anc)
            · exact huX
            · exact hslot_sub hu_anc
          · intro huX
            by_cases huj : u = j
            · right; exact huj ▸ hj_anc
            · by_cases hui : u = i
              · right; exact hui ▸ hanc.2
              · left; exact ⟨huj, hui, huX⟩
        · have hins_eq : insert i ((X.erase i).erase j) = X.erase j := by
            ext u
            by_cases hui : u = i
            · subst hui
              simp [hji.symm, hiX]
            · simp [hui]
          rw [hins_eq]
          ext u
          simp only [mem_sdiff, mem_erase, mem_singleton]
          constructor
          · rintro ⟨hu_anc, hnot⟩
            by_contra huj
            exact hnot ⟨huj, hslot_sub hu_anc⟩
          · rintro rfl
            exact ⟨hj_anc, fun h => h.1 rfl⟩
      intro p₁ hp₁ p₂ hp₂ hEq
      have hr₁ := hrec p₁ hp₁
      have hr₂ := hrec p₂ hp₂
      have hX_eq : p₁.1.1 = p₂.1.1 := by
        rw [← hr₁.1, ← hr₂.1, hEq]
      have hj_sing : ({p₁.1.2} : Finset β) = {p₂.1.2} := by
        rw [← hr₁.2, ← hr₂.2, hEq]
      have hj_eq : p₁.1.2 = p₂.1.2 :=
        mem_singleton.mp (by rw [← hj_sing]; exact mem_singleton_self _)
      have hslot_eq : p₁.2 = p₂.2 := congrArg (fun q : Finset β × Bool => q.2) hEq
      rcases p₁ with ⟨⟨X₁, j₁⟩, s₁⟩
      rcases p₂ with ⟨⟨X₂, j₂⟩, s₂⟩
      dsimp at hX_eq hj_eq hslot_eq
      rw [hX_eq, hj_eq, hslot_eq]
    have hcard_img : (claims i).card = ((claims i).image Φ).card :=
      (card_image_of_injOn hΦ_inj).symm
    have hsub : (claims i).image Φ ⊆ (blockedSet U i) ×ˢ (univ : Finset Bool) := by
      intro q hq
      rcases mem_image.mp hq with ⟨p, hp, rfl⟩
      exact hΦ_maps p hp
    have hprod_card : ((blockedSet U i) ×ˢ (univ : Finset Bool)).card = 2 * (blockedSet U i).card := by
      rw [card_product]
      have hbool : (univ : Finset Bool).card = 2 := by decide
      rw [hbool, Nat.mul_comm]
    rw [hcard_img, ← hprod_card]
    exact card_le_card hsub
  let localPay (X : Finset β) (i j : β) : ℕ :=
    if i ∈ X ∧ j ∈ commonLink V E X i then
      if (commonLink V E X i).card = 1 ∨ activeCount i X = 0 then 2 else 1
    else 0
  let suppPay (X : Finset β) (i j : β) : ℕ :=
    ∑ slot ∈ (univ : Finset Bool), if j ∈ X ∧ IsSoleClaim i X j slot then 1 else 0
  have h_local_budget :
      ∀ i ∈ V, ∀ X ∈ U, i ∈ X →
        (∑ j ∈ V, localPay X i j) ≤ 2 * (2 - activeCount i X) := by
    intro i hiV X hXU hiX
    have hsub_V : commonLink V E X i ⊆ V := filter_subset _ V
    have hsum_link :
        (∑ j ∈ V, localPay X i j) = ∑ j ∈ commonLink V E X i, localPay X i j := by
      symm
      refine sum_subset hsub_V ?_
      intro j _ hj_not
      dsimp [localPay]
      simp [hj_not]
    rw [hsum_link]
    have hle2 : (commonLink V E X i).card ≤ 2 := commonLink_card_le_two hH hXU hiX
    by_cases hc0 : (commonLink V E X i).card = 0
    · rw [card_eq_zero.mp hc0]
      simp
    · have hne : (commonLink V E X i).Nonempty := card_pos.mp (by omega)
      have hact_le1 : activeCount i X ≤ 1 := h_activeCount_le1_of_nonempty i hiV X hXU hne
      by_cases hc1 : (commonLink V E X i).card = 1
      · have hval :
            (∑ j ∈ commonLink V E X i, localPay X i j) =
              ∑ _j ∈ commonLink V E X i, 2 := by
          refine sum_congr rfl fun j hj => ?_
          dsimp [localPay]
          simp [hiX, hj, hc1]
        rw [hval, sum_const, nsmul_eq_mul, hc1]
        omega
      · have hc2 : (commonLink V E X i).card = 2 := by omega
        by_cases ha0 : activeCount i X = 0
        · have hval :
              (∑ j ∈ commonLink V E X i, localPay X i j) =
                ∑ _j ∈ commonLink V E X i, 2 := by
            refine sum_congr rfl fun j hj => ?_
            dsimp [localPay]
            simp [hiX, hj, ha0]
          rw [hval, sum_const, nsmul_eq_mul, hc2, ha0]
          omega
        · have ha1 : activeCount i X = 1 := by omega
          have hval :
              (∑ j ∈ commonLink V E X i, localPay X i j) =
                ∑ _j ∈ commonLink V E X i, 1 := by
            refine sum_congr rfl fun j hj => ?_
            dsimp [localPay]
            simp [hiX, hj, hc1, ha0]
          rw [hval, sum_const, nsmul_eq_mul, hc2, ha1]
          omega
  have h_locked_covered :
      ∀ X ∈ U, ∀ j ∈ V, j ∈ X → X.erase j ∉ U →
        2 ≤ ∑ i ∈ V, (localPay X i j + suppPay X i j) := by
    intro X hXU j _hjV hjX hlock
    let W : Finset β := X.filter fun i => j ∈ commonLink V E X i
    have hWV : W ⊆ V := Subset.trans (filter_subset _ X) (subset_V_of_mem_unionClosure hH hXU)
    have hW_ne : W.Nonempty := by
      rcases exists_witness_of_erase_notMem hH hXU hjX hlock with ⟨i, hiX, hj_link⟩
      exact ⟨i, mem_filter.mpr ⟨hiX, hj_link⟩⟩
    by_cases hW2 : 2 ≤ W.card
    · calc
        2 ≤ W.card := hW2
        _ = ∑ _i ∈ W, 1 := by simp
        _ ≤ ∑ i ∈ W, (localPay X i j + suppPay X i j) := by
          refine sum_le_sum fun i hiW => ?_
          have hiX : i ∈ X := (mem_filter.mp hiW).1
          have hj_link : j ∈ commonLink V E X i := (mem_filter.mp hiW).2
          have hloc_pos : 1 ≤ localPay X i j := by
            simp only [localPay, hiX, hj_link, and_self, ↓reduceIte]
            split_ifs <;> omega
          omega
        _ ≤ ∑ i ∈ V, (localPay X i j + suppPay X i j) :=
          sum_le_sum_of_subset hWV
    · have hW1 : W.card = 1 := by
        have hpos : 0 < W.card := card_pos.mpr hW_ne
        omega
      rcases card_eq_one.mp hW1 with ⟨i₀, hi₀_eq⟩
      have hi₀W : i₀ ∈ W := by rw [hi₀_eq]; exact mem_singleton_self i₀
      have hi₀V : i₀ ∈ V := hWV hi₀W
      have hi₀X : i₀ ∈ X := (mem_filter.mp hi₀W).1
      have hj_link₀ : j ∈ commonLink V E X i₀ := (mem_filter.mp hi₀W).2
      have hsole₀ : ∀ i' ∈ X, j ∈ commonLink V E X i' → i' = i₀ := by
        intro i' hi'X hj_link'
        have hm : i' ∈ W := mem_filter.mpr ⟨hi'X, hj_link'⟩
        rw [hi₀_eq] at hm
        exact mem_singleton.mp hm
      have hle2 : (commonLink V E X i₀).card ≤ 2 := commonLink_card_le_two hH hXU hi₀X
      have hact_le1 : activeCount i₀ X ≤ 1 :=
        h_activeCount_le1_of_nonempty i₀ hi₀V X hXU ⟨j, hj_link₀⟩
      have hsingle_ge2 : 2 ≤ localPay X i₀ j + suppPay X i₀ j := by
        by_cases hcond : (commonLink V E X i₀).card = 1 ∨ activeCount i₀ X = 0
        · have hloc2 : localPay X i₀ j = 2 := by
            simp only [localPay, hi₀X, hj_link₀, hcond, and_self, ↓reduceIte]
          omega
        · have hcond1 : (commonLink V E X i₀).card ≠ 1 := fun h => hcond (Or.inl h)
          have hcond2 : activeCount i₀ X ≠ 0 := fun h => hcond (Or.inr h)
          have hpos_link : 0 < (commonLink V E X i₀).card := card_pos.mpr ⟨j, hj_link₀⟩
          have hc2 : (commonLink V E X i₀).card = 2 := by omega
          have ha1 : activeCount i₀ X = 1 := by omega
          have hloc1 : localPay X i₀ j = 1 := by
            simp only [localPay, hi₀X, hj_link₀, hcond, and_self, ↓reduceIte]
          have hex_slot : ∃ slot : Bool, anchor i₀ slot ⊆ X := by
            dsimp [activeCount] at ha1
            by_cases h1 : e₁ i₀ ⊆ X
            · exact ⟨false, h1⟩
            · have h2 : e₂ i₀ ⊆ X := by
                by_contra hnot2
                simp [h1, hnot2] at ha1
              exact ⟨true, h2⟩
          rcases hex_slot with ⟨slot₀, hslot₀⟩
          have hclaim₀ : IsSoleClaim i₀ X j slot₀ :=
            ⟨hi₀X, hc2, hj_link₀, hsole₀, ha1, hslot₀⟩
          have hsupp1 : 1 ≤ suppPay X i₀ j := by
            dsimp [suppPay]
            refine single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ slot₀) |>.trans' ?_
            simp [hjX, hclaim₀]
          omega
      exact hsingle_ge2.trans
        (single_le_sum (f := fun i => localPay X i j + suppPay X i j)
          (fun _ _ => Nat.zero_le _) hi₀V)
  have h_global_lhs :
      2 * (∑ j ∈ V, (lockSet U j).card) ≤
        ∑ i ∈ V, ((∑ X ∈ U, ∑ j ∈ V, localPay X i j) + (claims i).card) := by
    have hlhs_eq :
        2 * (∑ j ∈ V, (lockSet U j).card) =
          ∑ X ∈ U, ∑ j ∈ V, if j ∈ X ∧ X.erase j ∉ U then 2 else 0 := by
      rw [mul_sum, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      dsimp [lockSet]
      rw [card_filter, mul_sum]
      refine sum_congr rfl fun X _ => ?_
      split_ifs <;> simp
    have hrhs_eq :
        (∑ i ∈ V, ((∑ X ∈ U, ∑ j ∈ V, localPay X i j) + (claims i).card)) =
          ∑ X ∈ U, ∑ j ∈ V, ∑ i ∈ V, (localPay X i j + suppPay X i j) := by
      have hsupp_eq :
          ∀ i ∈ V, (claims i).card = ∑ X ∈ U, ∑ j ∈ V, suppPay X i j := by
        intro i _
        dsimp [claims, suppPay]
        rw [card_filter, sum_product, sum_product]
      calc
        (∑ i ∈ V, ((∑ X ∈ U, ∑ j ∈ V, localPay X i j) + (claims i).card))
          = ∑ i ∈ V, ∑ X ∈ U, ∑ j ∈ V, (localPay X i j + suppPay X i j) := by
            refine sum_congr rfl fun i hi => ?_
            rw [hsupp_eq i hi, ← sum_add_distrib]
            refine sum_congr rfl fun X _ => sum_add_distrib.symm
        _ = ∑ X ∈ U, ∑ i ∈ V, ∑ j ∈ V, (localPay X i j + suppPay X i j) := sum_comm
        _ = ∑ X ∈ U, ∑ j ∈ V, ∑ i ∈ V, (localPay X i j + suppPay X i j) := by
            refine sum_congr rfl fun X _ => sum_comm
    rw [hlhs_eq, hrhs_eq]
    refine sum_le_sum fun X hXU => sum_le_sum fun j hjV => ?_
    split_ifs with hlock
    · exact h_locked_covered X hXU j hjV hlock.1 hlock.2
    · exact Nat.zero_le _
  have h_per_vertex_budget :
      ∀ i ∈ V,
        (∑ X ∈ U, ∑ j ∈ V, localPay X i j) +
          2 * ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) ≤
          4 * (inSet U i).card := by
    intro i hiV
    have ha := h_anchors i hiV
    have hsum_in :
        (∑ X ∈ U, ∑ j ∈ V, localPay X i j) =
          ∑ X ∈ inSet U i, ∑ j ∈ V, localPay X i j := by
      symm
      refine sum_subset (filter_subset _ U) ?_
      intro X _ hnot_in
      have hi_not : i ∉ X := fun hiX => hnot_in (mem_filter.mpr ⟨by assumption, hiX⟩)
      refine sum_eq_zero fun j _ => ?_
      dsimp [localPay]
      simp [hi_not]
    have hfilt1 : ((inSet U i).filter fun X => e₁ i ⊆ X) = U.filter fun X => e₁ i ⊆ X := by
      ext X
      simp only [inSet, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ha.2.1⟩, h.2⟩⟩
    have hfilt2 : ((inSet U i).filter fun X => e₂ i ⊆ X) = U.filter fun X => e₂ i ⊆ X := by
      ext X
      simp only [inSet, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ha.2.2.2.1⟩, h.2⟩⟩
    have hact_sum :
        (∑ X ∈ inSet U i, 2 * activeCount i X) =
          2 * ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) := by
      have h1 :
          (∑ X ∈ inSet U i, if e₁ i ⊆ X then (1 : ℕ) else 0) =
            (U.filter fun X => e₁ i ⊆ X).card := by
        rw [← hfilt1, card_filter]
      have h2 :
          (∑ X ∈ inSet U i, if e₂ i ⊆ X then (1 : ℕ) else 0) =
            (U.filter fun X => e₂ i ⊆ X).card := by
        rw [← hfilt2, card_filter]
      calc
        (∑ X ∈ inSet U i, 2 * activeCount i X)
          = 2 * ((∑ X ∈ inSet U i, if e₁ i ⊆ X then 1 else 0) +
              (∑ X ∈ inSet U i, if e₂ i ⊆ X then 1 else 0)) := by
            dsimp [activeCount]
            rw [← mul_sum, ← sum_add_distrib]
        _ = 2 * ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) := by
            rw [h1, h2]
    rw [hsum_in, ← hact_sum, ← sum_add_distrib]
    calc
      (∑ X ∈ inSet U i, ((∑ j ∈ V, localPay X i j) + 2 * activeCount i X))
        ≤ ∑ X ∈ inSet U i, (2 * (2 - activeCount i X) + 2 * activeCount i X) := by
          refine sum_le_sum fun X hXin => ?_
          have hXU : X ∈ U := (mem_filter.mp hXin).1
          have hiX : i ∈ X := (mem_filter.mp hXin).2
          exact Nat.add_le_add_right (h_local_budget i hiV X hXU hiX) _
      _ = ∑ _X ∈ inSet U i, 4 := by
          refine sum_congr rfl fun X _ => ?_
          have hle := h_activeCount_le2 i X
          omega
      _ = 4 * (inSet U i).card := by
          rw [sum_const]; simp [Nat.mul_comm]
  by_contra! hall_heavy
  have h_sum_strict :
      2 * (∑ _i ∈ V, U.card) <
        2 * ∑ i ∈ V,
          ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) := by
    rw [mul_sum, mul_sum]
    refine sum_lt_sum_of_nonempty hH.1 fun i hiV => ?_
    have ha := h_anchors i hiV
    have h1 : U.card < 2 * (U.filter fun X => e₁ i ⊆ X).card := hall_heavy (e₁ i) ha.1
    have h2 : U.card < 2 * (U.filter fun X => e₂ i ⊆ X).card := hall_heavy (e₂ i) ha.2.2.1
    omega
  have h_sum_upper :
      2 * ∑ i ∈ V,
          ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) ≤
        2 * (∑ _i ∈ V, U.card) := by
    have h1 :
        2 * (∑ i ∈ V, (lockSet U i).card) +
          2 * ∑ i ∈ V,
            ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) ≤
          2 * (∑ i ∈ V, (blockedSet U i).card) + 4 * (∑ i ∈ V, (inSet U i).card) := by
      have hstep :
          (∑ i ∈ V, ((∑ X ∈ U, ∑ j ∈ V, localPay X i j) + (claims i).card)) +
            2 * ∑ i ∈ V,
              ((U.filter fun X => e₁ i ⊆ X).card + (U.filter fun X => e₂ i ⊆ X).card) ≤
            2 * (∑ i ∈ V, (blockedSet U i).card) + 4 * (∑ i ∈ V, (inSet U i).card) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun i hiV => ?_
        have hb := h_per_vertex_budget i hiV
        have hc := h_claims_le i hiV
        omega
      exact le_trans (Nat.add_le_add_right h_global_lhs _) hstep
    have hid :
        2 * (∑ i ∈ V, (lockSet U i).card) + 2 * (∑ _i ∈ V, U.card) =
          2 * (∑ i ∈ V, (blockedSet U i).card) + 4 * (∑ i ∈ V, (inSet U i).card) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hlock_id := lockSet_card_add_total U i
      omega
    omega
  omega

end TruthMines.Results.FranklDualRankThree
