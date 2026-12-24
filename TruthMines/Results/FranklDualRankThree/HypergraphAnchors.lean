module

public import TruthMines.Results.FranklDualRankThree.IncidenceDual

/-!
# Union-Closure Structure, Common Links, Lock Identity, and Anchor Selection

Develops the structural combinatorics of a `T₁` rank-`≤ 3` hypergraph `(V, E)` and its edge-union
family `U = unionClosure E`:

* coverage characterization of `X ∈ unionClosure E`;
* common link `commonLink V E X i = {j ∈ V \ {i} : ∀ e ∈ activeEdges E X i, j ∈ e}`, its cardinality
  bound `≤ 2`, unique active-edge rigidity when `|commonLink| = 2`, and witness characterization of
  locked vertices `X.erase j ∉ unionClosure E`;
* subtraction-free deletion identity `|lockSet U i| + |U| = |blockedSet U i| + 2 * |inSet U i|`;
* existence of two incident anchor edges `(e₁, e₂)` at every vertex `i ∈ V` (for `2 ≤ |V|`) forcing
  `commonLink V E X i = ∅` whenever both anchors are active in `X`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FranklDualRankThree

open Finset

/-! ### Basic properties of `unionClosure E` -/

lemma subset_V_of_mem_unionClosure {β : Type*} [DecidableEq β] {V : Finset β}
    {E : Finset (Finset β)} (hH : IsT1RankThreeHypergraph V E) {X : Finset β}
    (hX : X ∈ unionClosure E) :
    X ⊆ V := by
  rcases mem_image.mp hX with ⟨S, hSE_pow, rfl⟩
  have hSE : S ⊆ E := mem_powerset.mp hSE_pow
  intro v hv
  rcases mem_biUnion.mp hv with ⟨e, heS, hve⟩
  exact (hH.2.2.1 e (hSE heS)).1 hve

lemma eq_active_biUnion {β : Type*} [DecidableEq β] {E : Finset (Finset β)} {X : Finset β}
    (hX : X ∈ unionClosure E) :
    X = (E.filter fun e => e ⊆ X).biUnion id := by
  rcases mem_image.mp hX with ⟨S, hSE_pow, rfl⟩
  have hSE : S ⊆ E := mem_powerset.mp hSE_pow
  ext v
  simp only [mem_biUnion, mem_filter, id]
  constructor
  · rintro ⟨e, heS, hve⟩
    refine ⟨e, ⟨hSE heS, ?_⟩, hve⟩
    intro u hue
    exact mem_biUnion.mpr ⟨e, heS, hue⟩
  · rintro ⟨e, ⟨_, heSub⟩, hve⟩
    exact mem_biUnion.mp (heSub hve)

lemma mem_unionClosure_of_covered {β : Type*} [DecidableEq β] {E : Finset (Finset β)}
    {Y : Finset β} (hcov : ∀ v ∈ Y, ∃ e ∈ E, v ∈ e ∧ e ⊆ Y) :
    Y ∈ unionClosure E := by
  let S : Finset (Finset β) := E.filter fun e => e ⊆ Y
  refine mem_image.mpr ⟨S, mem_powerset.mpr (filter_subset _ E), ?_⟩
  ext v
  simp only [S, mem_biUnion, mem_filter, id]
  constructor
  · rintro ⟨e, ⟨_, heY⟩, hve⟩
    exact heY hve
  · intro hvY
    rcases hcov v hvY with ⟨e, heE, hve, heY⟩
    exact ⟨e, ⟨heE, heY⟩, hve⟩

/-! ### Active incident edges, common links, and locked vertices -/

/-- Edges of `E` incident to `i` and contained in `X`. -/
def activeEdges {β : Type*} [DecidableEq β]
    (E : Finset (Finset β)) (X : Finset β) (i : β) : Finset (Finset β) :=
  E.filter fun e => i ∈ e ∧ e ⊆ X

/-- The common link `A_i(X)` of `i` in `X`: vertices `j ∈ V \ {i}` lying in every active edge of `i`
in `X`. -/
def commonLink {β : Type*} [DecidableEq β]
    (V : Finset β) (E : Finset (Finset β)) (X : Finset β) (i : β) : Finset β :=
  V.filter fun j => j ≠ i ∧ ∀ e ∈ activeEdges E X i, j ∈ e

lemma activeEdges_nonempty {β : Type*} [DecidableEq β] {E : Finset (Finset β)} {X : Finset β}
    {i : β} (hX : X ∈ unionClosure E) (hiX : i ∈ X) :
    (activeEdges E X i).Nonempty := by
  have hi_cov : i ∈ (E.filter fun e => e ⊆ X).biUnion id := by
    rw [← eq_active_biUnion hX]
    exact hiX
  rcases mem_biUnion.mp hi_cov with ⟨e, he_filt, hie⟩
  exact ⟨e, mem_filter.mpr ⟨(mem_filter.mp he_filt).1, hie, (mem_filter.mp he_filt).2⟩⟩

lemma commonLink_subset_erase {β : Type*} [DecidableEq β] {V : Finset β} {E : Finset (Finset β)}
    {X e : Finset β} {i : β} (he : e ∈ activeEdges E X i) :
    commonLink V E X i ⊆ e.erase i := by
  intro j hj
  have h1 := (mem_filter.mp hj).2
  exact mem_erase.mpr ⟨h1.1, h1.2 e he⟩

lemma commonLink_card_le_two {β : Type*} [DecidableEq β] {V : Finset β} {E : Finset (Finset β)}
    (hH : IsT1RankThreeHypergraph V E) {X : Finset β} {i : β}
    (hX : X ∈ unionClosure E) (hiX : i ∈ X) :
    (commonLink V E X i).card ≤ 2 := by
  rcases activeEdges_nonempty hX hiX with ⟨e, he⟩
  have heE : e ∈ E := (mem_filter.mp he).1
  have hie : i ∈ e := (mem_filter.mp he).2.1
  have he_le3 : e.card ≤ 3 := (hH.2.2.1 e heE).2.2
  have herase_le2 : (e.erase i).card ≤ 2 := by
    have hadd : (e.erase i).card + 1 = e.card := card_erase_add_one hie
    omega
  exact le_trans (card_le_card (commonLink_subset_erase he)) herase_le2

lemma activeEdge_eq_of_commonLink_card_two {β : Type*} [DecidableEq β] {V : Finset β}
    {E : Finset (Finset β)} (hH : IsT1RankThreeHypergraph V E) {X e : Finset β} {i : β}
    (hcard2 : (commonLink V E X i).card = 2) (he : e ∈ activeEdges E X i) :
    e = insert i (commonLink V E X i) := by
  have heE : e ∈ E := (mem_filter.mp he).1
  have hie : i ∈ e := (mem_filter.mp he).2.1
  have he_le3 : e.card ≤ 3 := (hH.2.2.1 e heE).2.2
  have herase_le2 : (e.erase i).card ≤ 2 := by
    have hadd : (e.erase i).card + 1 = e.card := card_erase_add_one hie
    omega
  have hEq_erase : commonLink V E X i = e.erase i :=
    eq_of_subset_of_card_le (commonLink_subset_erase he) (by rw [hcard2]; exact herase_le2)
  rw [hEq_erase, insert_erase hie]

lemma exists_witness_of_erase_notMem {β : Type*} [DecidableEq β] {V : Finset β}
    {E : Finset (Finset β)} (hH : IsT1RankThreeHypergraph V E) {X : Finset β} {j : β}
    (hX : X ∈ unionClosure E) (hjX : j ∈ X) (hlock : X.erase j ∉ unionClosure E) :
    ∃ i ∈ X, j ∈ commonLink V E X i := by
  have hXV : X ⊆ V := subset_V_of_mem_unionClosure hH hX
  have hjV : j ∈ V := hXV hjX
  by_contra! hnowit
  apply hlock
  refine mem_unionClosure_of_covered ?_
  intro i hi_er
  have hij : i ≠ j := (mem_erase.mp hi_er).1
  have hiX : i ∈ X := (mem_erase.mp hi_er).2
  have hnot : j ∉ commonLink V E X i := hnowit i hiX
  have hex : ∃ e ∈ activeEdges E X i, j ∉ e := by
    by_contra! hall
    exact hnot (mem_filter.mpr ⟨hjV, hij.symm, hall⟩)
  rcases hex with ⟨e, he_act, hj_not_e⟩
  have heE : e ∈ E := (mem_filter.mp he_act).1
  have hie : i ∈ e := (mem_filter.mp he_act).2.1
  have heX : e ⊆ X := (mem_filter.mp he_act).2.2
  refine ⟨e, heE, hie, ?_⟩
  intro u hue
  exact mem_erase.mpr ⟨fun huj => hj_not_e (huj ▸ hue), heX hue⟩

/-! ### Exact deletion-lock cardinality identity -/

/-- Members `X ∈ U` containing `i`. -/
def inSet {β : Type*} [DecidableEq β] (U : Finset (Finset β)) (i : β) : Finset (Finset β) :=
  U.filter fun X => i ∈ X

/-- Members `X ∈ U` in which `i ∈ X` is locked (`X.erase i ∉ U`). -/
def lockSet {β : Type*} [DecidableEq β] (U : Finset (Finset β)) (i : β) : Finset (Finset β) :=
  U.filter fun X => i ∈ X ∧ X.erase i ∉ U

/-- Members `Y ∈ U` avoiding `i` for which `insert i Y ∉ U` (`B_i`). -/
def blockedSet {β : Type*} [DecidableEq β] (U : Finset (Finset β)) (i : β) : Finset (Finset β) :=
  U.filter fun Y => i ∉ Y ∧ insert i Y ∉ U

lemma lockSet_card_add_total {β : Type*} [DecidableEq β] (U : Finset (Finset β)) (i : β) :
    (lockSet U i).card + U.card = (blockedSet U i).card + 2 * (inSet U i).card := by
  let outSet : Finset (Finset β) := U.filter fun Y => i ∉ Y
  let remSet : Finset (Finset β) := (inSet U i).filter fun X => X.erase i ∈ U
  let openOut : Finset (Finset β) := outSet.filter fun Y => insert i Y ∈ U
  have hU_part : (inSet U i).card + outSet.card = U.card :=
    Finset.card_filter_add_card_filter_not (fun X => i ∈ X)
  have hin_part : remSet.card + (lockSet U i).card = (inSet U i).card := by
    have hlock_eq : ((inSet U i).filter fun X => X.erase i ∉ U) = lockSet U i := by
      ext X
      simp [inSet, lockSet, and_assoc]
    simpa [remSet, hlock_eq] using
      (Finset.card_filter_add_card_filter_not (s := inSet U i) (fun X => X.erase i ∈ U))
  have hout_part : openOut.card + (blockedSet U i).card = outSet.card := by
    have hblk_eq : (outSet.filter fun Y => insert i Y ∉ U) = blockedSet U i := by
      ext Y
      simp [outSet, blockedSet, and_assoc]
    simpa [openOut, hblk_eq] using
      (Finset.card_filter_add_card_filter_not (s := outSet) (fun Y => insert i Y ∈ U))
  have hbij : remSet.card = openOut.card := by
    refine Finset.card_bij (fun X _ => X.erase i) ?_ ?_ ?_
    · intro X hX
      have hXU : X ∈ U := (mem_filter.mp (mem_filter.mp hX).1).1
      have hiX : i ∈ X := (mem_filter.mp (mem_filter.mp hX).1).2
      have herU : X.erase i ∈ U := (mem_filter.mp hX).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨herU, notMem_erase i X⟩, ?_⟩
      rwa [insert_erase hiX]
    · intro X₁ hX₁ X₂ hX₂ hEq
      have hi₁ : i ∈ X₁ := (mem_filter.mp (mem_filter.mp hX₁).1).2
      have hi₂ : i ∈ X₂ := (mem_filter.mp (mem_filter.mp hX₂).1).2
      rw [← insert_erase hi₁, ← insert_erase hi₂, hEq]
    · intro Y hY
      have hYU : Y ∈ U := (mem_filter.mp (mem_filter.mp hY).1).1
      have hiY : i ∉ Y := (mem_filter.mp (mem_filter.mp hY).1).2
      have hinsU : insert i Y ∈ U := (mem_filter.mp hY).2
      refine ⟨insert i Y, mem_filter.mpr ⟨mem_filter.mpr ⟨hinsU, mem_insert_self i Y⟩, ?_⟩,
        erase_insert hiY⟩
      rwa [erase_insert hiY]
  omega

/-! ### Anchor selection at each vertex -/

/-- Every vertex `i ∈ V` in a `T₁` rank-`≤ 3` hypergraph admits two incident edges `e₁, e₂ ∈ E`
such that both anchors active in `X` forces `commonLink V E X i = ∅`. -/
lemma exists_good_anchors {β : Type*} [DecidableEq β] {V : Finset β} {E : Finset (Finset β)}
    (hH : IsT1RankThreeHypergraph V E) {i : β} (hiV : i ∈ V) :
    ∃ e₁ e₂ : Finset β,
      e₁ ∈ E ∧ i ∈ e₁ ∧ e₂ ∈ E ∧ i ∈ e₂ ∧
      (∀ X ∈ unionClosure E, e₁ ⊆ X → e₂ ⊆ X → commonLink V E X i = ∅) := by
  classical
  by_cases hsing : ({i} : Finset β) ∈ E
  · refine ⟨{i}, {i}, hsing, mem_singleton_self i, hsing, mem_singleton_self i, ?_⟩
    intro X _ hsub _
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    have hj_ne : j ≠ i := (mem_filter.mp hj).2.1
    have hj_in : j ∈ ({i} : Finset β) :=
      (mem_filter.mp hj).2.2 {i} (mem_filter.mpr ⟨hsing, mem_singleton_self i, hsub⟩)
    exact hj_ne (mem_singleton.mp hj_in)
  · let Ei : Finset (Finset β) := E.filter fun e => i ∈ e
    have hEi_link_card : ∀ e ∈ Ei, 1 ≤ (e.erase i).card ∧ (e.erase i).card ≤ 2 := by
      intro e he
      have heE : e ∈ E := (mem_filter.mp he).1
      have hie : i ∈ e := (mem_filter.mp he).2
      have hle3 : e.card ≤ 3 := (hH.2.2.1 e heE).2.2
      have hadd : (e.erase i).card + 1 = e.card := card_erase_add_one hie
      have hne0 : (e.erase i).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have he_sing : e = {i} := by
          rw [← insert_erase hie, hempty]
          simp
        exact hsing (he_sing ▸ heE)
      exact ⟨Nat.succ_le_of_lt (card_pos.mpr hne0), by omega⟩
    have hEi_avoid : ∀ v ∈ V, ∃ e ∈ Ei, v ∉ e.erase i := by
      intro v hvV
      by_cases hvi : v = i
      · subst hvi
        rcases hH.2.2.2.1 v hvV with ⟨e, heE, hve⟩
        exact ⟨e, mem_filter.mpr ⟨heE, hve⟩, notMem_erase v e⟩
      · rcases hH.2.2.2.2 i hiV v hvV (Ne.symm hvi) with ⟨e, heE, hie, hvnot⟩
        exact ⟨e, mem_filter.mpr ⟨heE, hie⟩, fun hmem => hvnot (mem_of_mem_erase hmem)⟩
    by_cases hdisj : ∃ e₁ ∈ Ei, ∃ e₂ ∈ Ei, Disjoint (e₁.erase i) (e₂.erase i)
    · rcases hdisj with ⟨e₁, he₁, e₂, he₂, hdisj12⟩
      have he₁E : e₁ ∈ E := (mem_filter.mp he₁).1
      have hie₁ : i ∈ e₁ := (mem_filter.mp he₁).2
      have he₂E : e₂ ∈ E := (mem_filter.mp he₂).1
      have hie₂ : i ∈ e₂ := (mem_filter.mp he₂).2
      refine ⟨e₁, e₂, he₁E, hie₁, he₂E, hie₂, ?_⟩
      intro X _ hsub1 hsub2
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      have hj1 : j ∈ e₁.erase i :=
        commonLink_subset_erase (mem_filter.mpr ⟨he₁E, hie₁, hsub1⟩) hj
      have hj2 : j ∈ e₂.erase i :=
        commonLink_subset_erase (mem_filter.mpr ⟨he₂E, hie₂, hsub2⟩) hj
      exact disjoint_left.mp hdisj12 hj1 hj2
    · push Not at hdisj
      have hEi_card2 : ∀ e ∈ Ei, (e.erase i).card = 2 := by
        intro e he
        have hb := hEi_link_card e he
        by_contra hne2
        have hc1 : (e.erase i).card = 1 := by omega
        rcases card_eq_one.mp hc1 with ⟨v, hvEq⟩
        have hvV : v ∈ V := by
          have hvm : v ∈ e.erase i := by rw [hvEq]; exact mem_singleton_self v
          exact (hH.2.2.1 e (mem_filter.mp he).1).1 (mem_of_mem_erase hvm)
        rcases hEi_avoid v hvV with ⟨e', he', hvnot⟩
        have hd : Disjoint (e.erase i) (e'.erase i) := by
          rw [hvEq, disjoint_singleton_left]
          exact hvnot
        exact hdisj e he e' he' hd
      rcases hH.2.2.2.1 i hiV with ⟨e₁, he₁E, hie₁⟩
      have he₁ : e₁ ∈ Ei := mem_filter.mpr ⟨he₁E, hie₁⟩
      rcases card_eq_two.mp (hEi_card2 e₁ he₁) with ⟨a, b, _hab, he₁_er⟩
      have haV : a ∈ V := by
        have ham : a ∈ e₁.erase i := by rw [he₁_er]; simp
        exact (hH.2.2.1 e₁ he₁E).1 (mem_of_mem_erase ham)
      have hbV : b ∈ V := by
        have hbm : b ∈ e₁.erase i := by rw [he₁_er]; simp
        exact (hH.2.2.1 e₁ he₁E).1 (mem_of_mem_erase hbm)
      rcases hEi_avoid a haV with ⟨e₂, he₂, ha_not₂⟩
      rcases hEi_avoid b hbV with ⟨e₃, he₃, hb_not₃⟩
      have hnot_disj12 : ((e₁.erase i) ∩ (e₂.erase i)).Nonempty :=
        not_disjoint_iff_nonempty_inter.mp (hdisj e₁ he₁ e₂ he₂)
      have hb_in₂ : b ∈ e₂.erase i := by
        rcases hnot_disj12 with ⟨u, hu⟩
        have hu1 : u ∈ ({a, b} : Finset β) := by rw [← he₁_er]; exact (mem_inter.mp hu).1
        have hu2 : u ∈ e₂.erase i := (mem_inter.mp hu).2
        rcases mem_insert.mp hu1 with rfl | hub
        · exact False.elim (ha_not₂ hu2)
        · rwa [mem_singleton.mp hub] at hu2
      have hcard2_erase_b : ((e₂.erase i).erase b).card = 1 := by
        have hadd := card_erase_add_one hb_in₂
        have hc2 := hEi_card2 e₂ he₂
        omega
      rcases card_eq_one.mp hcard2_erase_b with ⟨c, hcEq⟩
      have hc_in₂ : c ∈ e₂.erase i :=
        mem_of_mem_erase (by rw [hcEq]; exact mem_singleton_self c)
      have he₂_er : e₂.erase i = {b, c} := by
        rw [← insert_erase hb_in₂, hcEq]
      have hca : c ≠ a := fun hEq => ha_not₂ (hEq ▸ hc_in₂)
      have ha_in₃ : a ∈ e₃.erase i := by
        rcases not_disjoint_iff_nonempty_inter.mp (hdisj e₁ he₁ e₃ he₃) with ⟨u, hu⟩
        have hu1 : u ∈ ({a, b} : Finset β) := by rw [← he₁_er]; exact (mem_inter.mp hu).1
        have hu3 : u ∈ e₃.erase i := (mem_inter.mp hu).2
        rcases mem_insert.mp hu1 with rfl | hub
        · exact hu3
        · exact False.elim (hb_not₃ ((mem_singleton.mp hub) ▸ hu3))
      have hc_in₃ : c ∈ e₃.erase i := by
        rcases not_disjoint_iff_nonempty_inter.mp (hdisj e₂ he₂ e₃ he₃) with ⟨u, hu⟩
        have hu2 : u ∈ ({b, c} : Finset β) := by rw [← he₂_er]; exact (mem_inter.mp hu).1
        have hu3 : u ∈ e₃.erase i := (mem_inter.mp hu).2
        rcases mem_insert.mp hu2 with rfl | huc
        · exact False.elim (hb_not₃ hu3)
        · rwa [mem_singleton.mp huc] at hu3
      have he₃_sub_12 : e₃ ⊆ e₁ ∪ e₂ := by
        have hac_sub : ({a, c} : Finset β) ⊆ e₃.erase i := by
          intro u hu
          rcases mem_insert.mp hu with rfl | huc
          · exact ha_in₃
          · rw [mem_singleton.mp huc]; exact hc_in₃
        have he₃_er : e₃.erase i = {a, c} :=
          (eq_of_subset_of_card_le hac_sub
            (by rw [hEi_card2 e₃ he₃, card_pair hca.symm])).symm
        have hie₃ : i ∈ e₃ := (mem_filter.mp he₃).2
        rw [← insert_erase hie₃, he₃_er]
        intro u hu
        rcases mem_insert.mp hu with rfl | huac
        · exact mem_union_left e₂ hie₁
        · rcases mem_insert.mp huac with hua | huc
          · rw [hua]
            have ha1 : a ∈ e₁ := mem_of_mem_erase (by rw [he₁_er]; simp)
            exact mem_union_left e₂ ha1
          · rw [mem_singleton.mp huc]
            have hc2 : c ∈ e₂ := mem_of_mem_erase hc_in₂
            exact mem_union_right e₁ hc2
      have he₂E : e₂ ∈ E := (mem_filter.mp he₂).1
      have hie₂ : i ∈ e₂ := (mem_filter.mp he₂).2
      have he₃E : e₃ ∈ E := (mem_filter.mp he₃).1
      have hie₃ : i ∈ e₃ := (mem_filter.mp he₃).2
      refine ⟨e₁, e₂, he₁E, hie₁, he₂E, hie₂, ?_⟩
      intro X _ hsub1 hsub2
      have hsub3 : e₃ ⊆ X := Subset.trans he₃_sub_12 (union_subset hsub1 hsub2)
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      have hj1 : j ∈ ({a, b} : Finset β) := by
        rw [← he₁_er]
        exact commonLink_subset_erase (mem_filter.mpr ⟨he₁E, hie₁, hsub1⟩) hj
      have hj2 : j ∈ ({b, c} : Finset β) := by
        rw [← he₂_er]
        exact commonLink_subset_erase (mem_filter.mpr ⟨he₂E, hie₂, hsub2⟩) hj
      have hj3 : j ∈ e₃.erase i :=
        commonLink_subset_erase (mem_filter.mpr ⟨he₃E, hie₃, hsub3⟩) hj
      rcases mem_insert.mp hj1 with rfl | hjb
      · exact ha_not₂ (by rw [he₂_er]; exact hj2)
      · rw [mem_singleton.mp hjb] at hj3
        exact hb_not₃ hj3

end TruthMines.Results.FranklDualRankThree
