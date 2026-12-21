import Mathlib.Data.Fintype.Prod
import TruthMines.CaccettaHaggkvistGirth.RootedDeficit

/-!
# Four-step Caccetta–Häggkvist at independence number three

The specification at the end is the unweighted conjectured order bound under the
single extra assumption that there is no independent four-set.  In particular
its root is not assumed to attain the minimum degree.  The results preceding it
extract the root and establish its intersection properties without assuming
the specification.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth
namespace Digraph

variable {V : Type*} {D : Digraph V}

private theorem forbidden_four_walk (hf : ¬ D.HasCycleAtMost 4) {a b c e : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hce : D.Adj c e) (hea : D.Adj e a) : False := by
  have h : D.IsWalk a a [b,c,e,a] := ⟨hab,hbc,hce,hea,rfl⟩
  obtain ⟨p,hp,hpl⟩ := exists_isCycle_le_of_closedWalk (n := 4) rfl (by simp) h
  exact hf ⟨p,hp,hpl⟩

/-- Positive one- or two-step reachability cannot hold in both directions. -/
theorem reachesInTwo_asymm (hf : ¬ D.HasCycleAtMost 4) {a b : V}
    (hab : D.reachesInTwo a b) : ¬ D.reachesInTwo b a := by
  have h3 : D.Is3Free := fun h => hf (h.mono (by decide))
  intro hba
  rcases hab with hab | ⟨x,hax,hxb⟩ <;> rcases hba with hba | ⟨y,hby,hya⟩
  · exact h3.not_adj_symm hab hba
  · exact h3.not_triangle hab hby hya
  · exact h3.not_triangle hax hxb hba
  · exact forbidden_four_walk hf hax hxb hby hya

/-- Digraph of positive paths of length at most two. -/
def twoStepDigraph (D : Digraph V) (hf : ¬ D.HasCycleAtMost 4) : Digraph V where
  Adj := D.reachesInTwo
  loopless _ h := reachesInTwo_asymm hf h h

variable [Fintype V] [DecidableEq V] [DecidableRel D.Adj]

/-- The two-step graph counts exactly the two strict outgoing layers. -/
theorem twoStep_out_eq (hf : ¬ D.HasCycleAtMost 4) (a : V)
    [DecidableRel (D.twoStepDigraph hf).Adj] :
    (D.twoStepDigraph hf).outNeighbors a = D.outNeighbors a ∪ D.strictSecondOut a := by
  ext z
  rw [mem_outNeighbors, Finset.mem_union, mem_outNeighbors, mem_strictSecondOut]
  change (D.Adj a z ∨ ∃ u, D.Adj a u ∧ D.Adj u z) ↔ _
  constructor
  · rintro (h | ⟨u,hau,huz⟩)
    · exact Or.inl h
    · by_cases haz : D.Adj a z
      · exact Or.inl haz
      · exact Or.inr ⟨⟨u,hau,huz⟩, fun h => (show D.Is3Free from
          fun hc => hf (hc.mono (by decide))).not_adj_symm hau (h ▸ huz),haz⟩
  · rintro (h | ⟨hw,_,_⟩)
    · exact Or.inl h
    · exact Or.inr hw

/-- Any graph on at most 4d vertices without a cycle of length at most four
has a root with fewer than 2d first- and second-layer vertices together. -/
theorem exists_deficient_two_layer_root [Nonempty V] (hf : ¬ D.HasCycleAtMost 4) {d : ℕ}
    (hn : Fintype.card V ≤ 4*d) :
    ∃ a : V, (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d := by
  classical
  let H := D.twoStepDigraph hf
  have hex : ∃ a : V, H.outDegree a ≤ H.inDegree a := by
    by_contra hh
    push Not at hh
    have hs : (∑ a : V, H.inDegree a) < ∑ a : V, H.outDegree a :=
      Finset.sum_lt_sum (fun x _ => (hh x).le)
        ⟨Classical.choice (inferInstance : Nonempty V), Finset.mem_univ _, hh _⟩
    rw [H.sum_inDegree_eq_sum_outDegree] at hs
    exact (Nat.lt_irrefl _ hs)
  obtain ⟨a,ha⟩ := hex
  have hdis : Disjoint (H.outNeighbors a) (H.inNeighbors a) := by
    apply Finset.disjoint_left.mpr
    intro y hx hy
    exact reachesInTwo_asymm hf (mem_outNeighbors.mp hx) (mem_inNeighbors.mp hy)
  have hless : (H.outNeighbors a ∪ H.inNeighbors a).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _,fun he => ?_⟩
    have hm : a ∈ H.outNeighbors a ∪ H.inNeighbors a := he ▸ Finset.mem_univ a
    rcases Finset.mem_union.mp hm with hx | hx
    · exact H.loopless a (mem_outNeighbors.mp hx)
    · exact H.loopless a (mem_inNeighbors.mp hx)
  rw [Finset.card_union_of_disjoint hdis] at hless
  change (H.outNeighbors a).card ≤ (H.inNeighbors a).card at ha
  refine ⟨a,?_⟩
  have hout : H.outNeighbors a = D.outNeighbors a ∪ D.strictSecondOut a := D.twoStep_out_eq hf a
  rw [← hout]
  omega

/-- The root is neutral to each strict-second-layer point. -/
theorem strictSecond_neutral_root (hf : ¬ D.HasCycleAtMost 4) {a z : V}
    (hz : z ∈ D.strictSecondOut a) : D.nonAdjacentPair a z := by
  obtain ⟨⟨u,hau,huz⟩,hne,hn⟩ := mem_strictSecondOut.mp hz
  have h3 : D.Is3Free := fun h => hf (h.mono (by decide))
  exact ⟨Ne.symm hne,hn,h3.not_triangle hau huz⟩

/-- Global independence three becomes independence two in the strict second
layer at any root, with the root itself providing the fourth vertex. -/
theorem noIndependentThree_strictSecondOut (hf : ¬ D.HasCycleAtMost 4)
    (ha : D.noIndependentFour) (a : V) :
    D.noIndependentThreeOn (· ∈ D.strictSecondOut a) := by
  intro x y z hx hy hz hxy hxz
  exact ha a x y z (strictSecond_neutral_root hf hx) (strictSecond_neutral_root hf hy)
    (strictSecond_neutral_root hf hz) hxy hxz

/-- Any pair of first-layer vertices at a deficient root has a common child
in its first two rows. -/
theorem first_layer_pair_common (hf : ¬ D.HasCycleAtMost 4) {d : ℕ}
    (hm : D.HasMinOutDegree d) {a x y : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d)
    (hx : D.Adj a x) (hy : D.Adj a y) :
    ∃ z ∈ D.outNeighbors a ∪ D.strictSecondOut a, D.Adj x z ∧ D.Adj y z := by
  classical
  have h3 : D.Is3Free := fun h => hf (h.mono (by decide))
  have hsx := outNeighbors_subset_two_layers hx (h3.not_adj_symm hx)
  have hsy := outNeighbors_subset_two_layers hy (h3.not_adj_symm hy)
  by_contra hall
  have hdis : Disjoint (D.outNeighbors x) (D.outNeighbors y) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hall ⟨v,hsx hv,mem_outNeighbors.mp hv,mem_outNeighbors.mp hv'⟩
  have hu := Finset.card_le_card (Finset.union_subset hsx hsy)
  rw [Finset.card_union_of_disjoint hdis] at hu
  have hmx : d ≤ (D.outNeighbors x).card := hm x
  have hmy : d ≤ (D.outNeighbors y).card := hm y
  omega

/-- Three (not necessarily distinct) first-layer vertices have a common
positive descendant in the two-layer ball. This is stronger than pairwise
intersection: each of the three paths has length one or two. -/
theorem first_layer_triple_common (hf : ¬ D.HasCycleAtMost 4)
    (hi : D.noIndependentFour) {d : ℕ} (hm : D.HasMinOutDegree d) {a x y z : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d)
    (hx : D.Adj a x) (hy : D.Adj a y) (hz : D.Adj a z) :
    ∃ v ∈ D.outNeighbors a ∪ D.strictSecondOut a,
      D.reachesInTwo x v ∧ D.reachesInTwo y v ∧ D.reachesInTwo z v := by
  obtain ⟨p,hp,hxp,hyp⟩ := first_layer_pair_common hf hm hb hx hy
  obtain ⟨q,hq,hyq,hzq⟩ := first_layer_pair_common hf hm hb hy hz
  obtain ⟨r,hr,hzr,hxr⟩ := first_layer_pair_common hf hm hb hz hx
  by_cases hps : p ∈ D.outNeighbors a
  · obtain ⟨v,hv,hpv,hzv⟩ := first_layer_pair_common hf hm hb (mem_outNeighbors.mp hps) hz
    exact ⟨v,hv,Or.inr ⟨p,hxp,hpv⟩,Or.inr ⟨p,hyp,hpv⟩,Or.inl hzv⟩
  by_cases hqs : q ∈ D.outNeighbors a
  · obtain ⟨v,hv,hqv,hxv⟩ := first_layer_pair_common hf hm hb (mem_outNeighbors.mp hqs) hx
    exact ⟨v,hv,Or.inl hxv,Or.inr ⟨q,hyq,hqv⟩,Or.inr ⟨q,hzq,hqv⟩⟩
  by_cases hrs : r ∈ D.outNeighbors a
  · obtain ⟨v,hv,hrv,hyv⟩ := first_layer_pair_common hf hm hb (mem_outNeighbors.mp hrs) hy
    exact ⟨v,hv,Or.inr ⟨r,hxr,hrv⟩,Or.inl hyv,Or.inr ⟨r,hzr,hrv⟩⟩
  have hpa := (Finset.mem_union.mp hp).resolve_left hps
  have hqa := (Finset.mem_union.mp hq).resolve_left hqs
  have hra := (Finset.mem_union.mp hr).resolve_left hrs
  have hcase : p = q ∨ p = r ∨ q = r ∨ D.Adj p q ∨ D.Adj q p ∨ D.Adj p r ∨
      D.Adj r p ∨ D.Adj q r ∨ D.Adj r q := by
    by_contra! h
    obtain ⟨hpq,hpr,hqr,hpq₁,hpq₂,hpr₁,hpr₂,hqr₁,hqr₂⟩ := h
    exact noIndependentThree_strictSecondOut hf hi a p q r hpa hqa hra
      ⟨hpq,hpq₁,hpq₂⟩ ⟨hpr,hpr₁,hpr₂⟩ ⟨hqr,hqr₁,hqr₂⟩
  rcases hcase with h | h | h | h | h | h | h | h | h
  · subst q
    exact ⟨p,hp,Or.inl hxp,Or.inl hyp,Or.inl hzq⟩
  · subst r
    exact ⟨p,hp,Or.inl hxp,Or.inl hyp,Or.inl hzr⟩
  · subst r
    exact ⟨q,hq,Or.inl hxr,Or.inl hyq,Or.inl hzq⟩
  · exact ⟨q,hq,Or.inr ⟨p,hxp,h⟩,Or.inl hyq,Or.inl hzq⟩
  · exact ⟨p,hp,Or.inl hxp,Or.inl hyp,Or.inr ⟨q,hzq,h⟩⟩
  · exact ⟨r,hr,Or.inl hxr,Or.inr ⟨p,hyp,h⟩,Or.inl hzr⟩
  · exact ⟨p,hp,Or.inl hxp,Or.inl hyp,Or.inr ⟨r,hzr,h⟩⟩
  · exact ⟨r,hr,Or.inl hxr,Or.inr ⟨q,hyq,h⟩,Or.inl hzr⟩
  · exact ⟨q,hq,Or.inr ⟨r,hxr,h⟩,Or.inl hyq,Or.inl hzq⟩

/-- Distance zero, one or two, with any intermediate vertex in the specified
induced vertex set. The endpoints are supplied by each caller. -/
def reachesWithinTwoOn (D : Digraph V) (S : Finset V) (x q : V) : Prop :=
  x = q ∨ D.Adj x q ∨ ∃ u ∈ S, D.Adj x u ∧ D.Adj u q

private theorem reachesWithinTwoOn_mono {S T : Finset V} (hst : S ⊆ T) {x q : V}
    (h : D.reachesWithinTwoOn S x q) : D.reachesWithinTwoOn T x q := by
  rcases h with h | h | ⟨u,hu,hxu,huq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨u,hst hu,hxu,huq⟩)

/-- The finite quasi-kernel lemma (Chvátal--Lovász), oriented toward
absorption. Importantly all two-step paths stay in the induced subdigraph. -/
theorem exists_independent_absorbing_two_on (D : Digraph V) (S : Finset V) :
    ∃ Q ⊆ S, (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ¬ D.Adj x y) ∧
      ∀ x ∈ S, ∃ q ∈ Q, D.reachesWithinTwoOn S x q := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨v,hv⟩ := hs
      let T := S.filter (fun x => x ≠ v ∧ ¬ D.Adj x v)
      have hts : T ⊆ S := Finset.filter_subset _ _
      have hvt : v ∉ T := by simp [T]
      have hlt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hts,fun h => hvt (h.symm ▸ hv)⟩
      obtain ⟨Q,hqt,hi,ha⟩ := ih T hlt
      have hqs : Q ⊆ S := hqt.trans hts
      have houtside : ∀ x ∈ S, x ∉ T → x = v ∨ D.Adj x v := by
        intro x hx hxt
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          by_contra h
          exact hxt (Finset.mem_filter.mpr ⟨hx,hxv,h⟩)
      by_cases hh : ∃ q ∈ Q, D.Adj v q
      · obtain ⟨q,hq,hvq⟩ := hh
        refine ⟨Q,hqs,hi,?_⟩
        intro x hx
        by_cases hxt : x ∈ T
        · obtain ⟨j,hj,hxj⟩ := ha x hxt
          exact ⟨j,hj,reachesWithinTwoOn_mono hts hxj⟩
        · rcases houtside x hx hxt with rfl | hxv
          · exact ⟨q,hq,Or.inr (Or.inl hvq)⟩
          · exact ⟨q,hq,Or.inr (Or.inr ⟨v,hv,hxv,hvq⟩)⟩
      · refine ⟨insert v Q,Finset.insert_subset hv hqs,?_,?_⟩
        · intro x hx y hy hne
          by_cases hxv : x = v
          · subst x
            exact fun h => hh ⟨y,(Finset.mem_insert.mp hy).resolve_left (Ne.symm hne),h⟩
          have hxq := (Finset.mem_insert.mp hx).resolve_left hxv
          by_cases hyv : y = v
          · subst y
            exact (Finset.mem_filter.mp (hqt hxq)).2.2
          exact hi x hxq y ((Finset.mem_insert.mp hy).resolve_left hyv) hne
        · intro x hx
          by_cases hxt : x ∈ T
          · obtain ⟨j,hj,hxj⟩ := ha x hxt
            exact ⟨j,Finset.mem_insert_of_mem hj,reachesWithinTwoOn_mono hts hxj⟩
          · rcases houtside x hx hxt with he | hxv
            · subst x
              exact ⟨v,Finset.mem_insert_self _ _,Or.inl rfl⟩
            · exact ⟨v,Finset.mem_insert_self _ _,Or.inr (Or.inl hxv)⟩
    · have hse : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      refine ⟨∅,Finset.Subset.rfl,?_,?_⟩ <;> simp

/-- Positive reachability in at most three steps. -/
def reachesInThree (D : Digraph V) (x y : V) : Prop :=
  D.reachesInTwo x y ∨ ∃ u v, D.Adj x u ∧ D.Adj u v ∧ D.Adj v y

/-- In a girth-four-free saturated digraph, every missing nondiagonal arc
has a short return. This formulation does not presume a minimum-degree root. -/
def fourSaturated (D : Digraph V) : Prop :=
  ∀ a w, a ≠ w → ¬ D.Adj a w → D.reachesInThree w a

private def adjoinArc (D : Digraph V) (a w : V) (hne : a ≠ w) : Digraph V where
  Adj x y := D.Adj x y ∨ x = a ∧ y = w
  loopless x h := by
    rcases h with h | ⟨h₁,h₂⟩
    · exact D.loopless x h
    · exact hne (h₁.symm.trans h₂)

private theorem free_four_of_small_walks {H : Digraph V}
    (h₂ : ∀ a b, H.Adj a b → H.Adj b a → False)
    (h₃ : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → False)
    (h₄ : ∀ a b c e, H.Adj a b → H.Adj b c → H.Adj c e → H.Adj e a → False) :
    ¬ H.HasCycleAtMost 4 := by
  rintro ⟨l,hl,hc⟩
  cases l with
  | nil => exact hl
  | cons a l =>
    cases l with
    | nil => exact H.loopless a hl.2.1
    | cons b l =>
      cases l with
      | nil => exact h₂ a b hl.2.1 hl.2.2.1
      | cons c l =>
        cases l with
        | nil => exact h₃ a b c hl.2.1 hl.2.2.1 hl.2.2.2.1
        | cons e l =>
          cases l with
          | nil => exact h₄ a b c e hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1
          | cons v t => simp at hc

private theorem adjoinArc_still_free (hf : ¬ D.HasCycleAtMost 4) {a w : V}
    (haw : a ≠ w) (hn : ¬ D.reachesInThree w a) :
    ¬ (D.adjoinArc a w haw).HasCycleAtMost 4 := by
  have fh : D.Is3Free := fun h => hf (h.mono (by decide))
  have old₂ (x y : V) (h : D.Adj x y) (j : D.Adj y x) : False := fh.not_adj_symm h j
  have old₃ (x y z : V) (h : D.Adj x y) (j : D.Adj y z) (k : D.Adj z x) :
      False := fh.not_triangle h j k
  have old₄ (x y z t : V) (h : D.Adj x y) (j : D.Adj y z) (k : D.Adj z t)
      (m : D.Adj t x) : False := forbidden_four_walk hf h j k m
  have no₁ (h : D.Adj w a) : False := hn (Or.inl (Or.inl h))
  have no₂ (x : V) (h : D.Adj w x) (j : D.Adj x a) : False :=
    hn (Or.inl (Or.inr ⟨x,h,j⟩))
  have no₃ (x y : V) (h : D.Adj w x) (j : D.Adj x y) (k : D.Adj y a) : False :=
    hn (Or.inr ⟨x,y,h,j,k⟩)
  apply free_four_of_small_walks
  · intro x y h₁ h₂
    simp only [adjoinArc] at h₁ h₂
    rcases h₁ with h₁ | ⟨h₁,h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂,h₂'⟩ <;>
      subst_vars <;> solve_by_elim [old₂,no₁,haw]
  · intro x y z h₁ h₂ h₃
    simp only [adjoinArc] at h₁ h₂ h₃
    rcases h₁ with h₁ | ⟨h₁,h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂,h₂'⟩ <;>
      rcases h₃ with h₃ | ⟨h₃,h₃'⟩ <;> subst_vars <;> solve_by_elim [old₃,no₁,no₂,haw]
  · intro x y z t h₁ h₂ h₃ h₄
    simp only [adjoinArc] at h₁ h₂ h₃ h₄
    rcases h₁ with h₁ | ⟨h₁,h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂,h₂'⟩ <;>
      rcases h₃ with h₃ | ⟨h₃,h₃'⟩ <;> rcases h₄ with h₄ | ⟨h₄,h₄'⟩ <;>
      subst_vars <;> solve_by_elim [old₄,no₁,no₂,no₃,haw]

private noncomputable def missingArcs (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => ¬ D.Adj p.1 p.2)

private theorem mem_missingArcs {H : Digraph V} (p : V × V) :
    p ∈ H.missingArcs ↔ ¬ H.Adj p.1 p.2 := by
  classical
  simp [missingArcs]

/-- Saturate on the original vertex type, preserving every original arc and
the absence of short directed cycles. -/
theorem exists_four_saturation (D : Digraph V) (hf : ¬ D.HasCycleAtMost 4) :
    ∃ E : Digraph V, (∀ x y, D.Adj x y → E.Adj x y) ∧
      ¬ E.HasCycleAtMost 4 ∧ E.fourSaturated := by
  classical
  suffices aux : ∀ k (H : Digraph V), H.missingArcs.card = k → ¬ H.HasCycleAtMost 4 →
      ∃ E : Digraph V, (∀ x y, H.Adj x y → E.Adj x y) ∧
        ¬ E.HasCycleAtMost 4 ∧ E.fourSaturated by
    exact aux _ D rfl hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hk hH
    by_cases hs : H.fourSaturated
    · exact ⟨H,fun _ _ h => h,hH,hs⟩
    rw [fourSaturated] at hs
    push Not at hs
    obtain ⟨a,w,haw,hn,hr⟩ := hs
    let G := H.adjoinArc a w haw
    have hy : ¬ G.HasCycleAtMost 4 := adjoinArc_still_free hH haw hr
    have inc : ∀ x y, H.Adj x y → G.Adj x y := fun _ _ h => Or.inl h
    have hsub : G.missingArcs ⊆ H.missingArcs := by
      intro p hp
      exact (mem_missingArcs p).mpr (fun h => (mem_missingArcs p).mp hp (inc _ _ h))
    have hnmem : (a,w) ∉ G.missingArcs :=
      fun h => (mem_missingArcs (a,w)).mp h (Or.inr ⟨rfl,rfl⟩)
    have hmem : (a,w) ∈ H.missingArcs := (mem_missingArcs (a,w)).mpr hn
    have hlt : G.missingArcs ⊂ H.missingArcs :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => hnmem (h.symm ▸ hmem)⟩
    have hlt' : G.missingArcs.card < k := hk ▸ Finset.card_lt_card hlt
    obtain ⟨E,hE,hEf,hEs⟩ := ih _ hlt' G rfl hy
    exact ⟨E,fun x y h => hE x y (inc x y h),hEf,hEs⟩

/-- Every strict second-layer vertex at a saturated root has an outgoing arc
outside both forward layers, as the first edge of a three-step return. -/
theorem exists_outer_return_of_strictSecond (hf : ¬ D.HasCycleAtMost 4)
    (hs : D.fourSaturated) {a w : V} (hw : w ∈ D.strictSecondOut a) :
    ∃ r s, r ∉ D.outNeighbors a ∪ D.strictSecondOut a ∧
      D.Adj w r ∧ D.Adj r s ∧ D.Adj s a := by
  have hh := strictSecond_neutral_root hf hw
  have haw : D.reachesInTwo a w := Or.inr (mem_strictSecondOut.mp hw).1
  rcases hs a w hh.1 hh.2.1 with h | ⟨r,s,hwr,hrs,hsa⟩
  · exact (reachesInTwo_asymm hf haw h).elim
  refine ⟨r,s,?_,hwr,hrs,hsa⟩
  intro hr
  have har : D.reachesInTwo a r := by
    rcases Finset.mem_union.mp hr with h | h
    · exact Or.inl (mem_outNeighbors.mp h)
    · exact Or.inr (mem_strictSecondOut.mp h).1
  exact reachesInTwo_asymm hf har (Or.inr ⟨s,hrs,hsa⟩)

/-- Outside the two-layer ball, every vertex sends to at least one member of
an independent triple in the first layer. -/
theorem outside_hits_independent_first_triple (hf : ¬ D.HasCycleAtMost 4)
    (hi : D.noIndependentFour) {a x y z r : V}
    (hx : D.Adj a x) (hy : D.Adj a y) (hz : D.Adj a z)
    (hxy : D.nonAdjacentPair x y) (hxz : D.nonAdjacentPair x z)
    (hyz : D.nonAdjacentPair y z) (hr : r ∉ D.outNeighbors a ∪ D.strictSecondOut a) :
    D.Adj r x ∨ D.Adj r y ∨ D.Adj r z := by
  have h3 : D.Is3Free := fun h => hf (h.mono (by decide))
  have hn {t : V} (ht : D.Adj a t) (hnt : ¬ D.Adj r t) : D.nonAdjacentPair r t := by
    refine ⟨?_,hnt,?_⟩
    · intro he
      exact hr (he ▸ Finset.mem_union_left _ (mem_outNeighbors.mpr ht))
    · intro htr
      exact hr (outNeighbors_subset_two_layers ht (h3.not_adj_symm ht) (mem_outNeighbors.mpr htr))
  by_contra! h
  exact hi r x y z (hn hx h.1) (hn hy h.2.1) (hn hz h.2.2) hxy hxz hyz

/-- For a pairwise nonadjacent triple, the common positive descendant at a
deficient saturated root can be chosen in the first layer, not just the ball. -/
theorem independent_first_triple_common_in_first (hf : ¬ D.HasCycleAtMost 4)
    (hs : D.fourSaturated) (hi : D.noIndependentFour) {d : ℕ}
    (hm : D.HasMinOutDegree d) {a x y z : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d)
    (hx : D.Adj a x) (hy : D.Adj a y) (hz : D.Adj a z)
    (hxy : D.nonAdjacentPair x y) (hxz : D.nonAdjacentPair x z)
    (hyz : D.nonAdjacentPair y z) :
    ∃ w ∈ D.outNeighbors a, D.reachesInTwo x w ∧ D.reachesInTwo y w ∧ D.reachesInTwo z w := by
  obtain ⟨w,hw,hxw,hyw,hzw⟩ := first_layer_triple_common hf hi hm hb hx hy hz
  rcases Finset.mem_union.mp hw with hw | hw
  · exact ⟨w,hw,hxw,hyw,hzw⟩
  obtain ⟨r,s,hr,hwr,_,_⟩ := exists_outer_return_of_strictSecond hf hs hw
  rcases outside_hits_independent_first_triple hf hi hx hy hz hxy hxz hyz hr with hrx | hry | hrz
  · exact (reachesInTwo_asymm hf hxw (Or.inr ⟨r,hwr,hrx⟩)).elim
  · exact (reachesInTwo_asymm hf hyw (Or.inr ⟨r,hwr,hry⟩)).elim
  · exact (reachesInTwo_asymm hf hzw (Or.inr ⟨r,hwr,hrz⟩)).elim

private theorem not_absorbed_back (hf : ¬ D.HasCycleAtMost 4) {x w : V} {S : Finset V}
    (hxw : D.reachesInTwo x w) : ¬ D.reachesWithinTwoOn S w x := by
  rintro (he | h | ⟨r,_,hwr,hrx⟩)
  · subst w
    exact reachesInTwo_asymm hf hxw hxw
  · exact reachesInTwo_asymm hf hxw (Or.inl h)
  · exact reachesInTwo_asymm hf hxw (Or.inr ⟨r,hwr,hrx⟩)

/-- An independent triple cannot absorb the first layer in distance two. -/
theorem independent_first_triple_not_absorbing (hf : ¬ D.HasCycleAtMost 4)
    (hs : D.fourSaturated) (hi : D.noIndependentFour) {d : ℕ}
    (hm : D.HasMinOutDegree d) {a x y z : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d)
    (hx : D.Adj a x) (hy : D.Adj a y) (hz : D.Adj a z)
    (hxy : D.nonAdjacentPair x y) (hxz : D.nonAdjacentPair x z)
    (hyz : D.nonAdjacentPair y z) :
    ∃ w ∈ D.outNeighbors a, ¬ D.reachesWithinTwoOn (D.outNeighbors a) w x ∧
      ¬ D.reachesWithinTwoOn (D.outNeighbors a) w y ∧
      ¬ D.reachesWithinTwoOn (D.outNeighbors a) w z := by
  obtain ⟨w,hw,hxw,hyw,hzw⟩ :=
    independent_first_triple_common_in_first hf hs hi hm hb hx hy hz hxy hxz hyz
  exact ⟨w,hw,not_absorbed_back hf hxw,not_absorbed_back hf hyw,not_absorbed_back hf hzw⟩

/-- A degree lower bound combined with the deficient root makes the first
layer sinkless, without assuming that the root has minimum degree. -/
theorem deficient_first_layer_sinkless (hf : ¬ D.HasCycleAtMost 4) {d : ℕ}
    (hm : D.HasMinOutDegree d) {a x : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d) (hx : D.Adj a x) :
    ∃ y ∈ D.outNeighbors a, D.Adj x y := by
  have h3 : D.Is3Free := fun h => hf (h.mono (by decide))
  have dis : Disjoint (D.outNeighbors a) (D.strictSecondOut a) := by
    apply Finset.disjoint_left.mpr
    exact fun y h hy => (mem_strictSecondOut.mp hy).2.2 (mem_outNeighbors.mp h)
  have hn : (D.strictSecondOut a).card < d := by
    rw [Finset.card_union_of_disjoint dis] at hb
    have hm' : d ≤ (D.outNeighbors a).card := hm a
    omega
  by_contra he
  have hsub : D.outNeighbors x ⊆ D.strictSecondOut a := by
    intro y hy
    have ht := outNeighbors_subset_two_layers hx (h3.not_adj_symm hx) hy
    exact (Finset.mem_union.mp ht).resolve_left (fun hs => he ⟨y,hs,mem_outNeighbors.mp hy⟩)
  have hm' : d ≤ (D.outNeighbors x).card := hm x
  exact (Nat.not_le_of_lt hn) (hm'.trans (Finset.card_le_card hsub))

/-- Every deficient root in a saturated counterexample has a maximal
independent pair that absorbs its entire first layer internally in two steps.
This has no assumption on the independence number of the first layer. -/
theorem exists_absorbing_pair_at_deficient_root (hf : ¬ D.HasCycleAtMost 4)
    (hs : D.fourSaturated) (hi : D.noIndependentFour) {d : ℕ}
    (hd : 0 < d) (hm : D.HasMinOutDegree d) {a : V}
    (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d) :
    ∃ q₀ ∈ D.outNeighbors a, ∃ q₁ ∈ D.outNeighbors a,
      D.nonAdjacentPair q₀ q₁ ∧
      (∀ x ∈ D.outNeighbors a, D.reachesWithinTwoOn (D.outNeighbors a) x q₀ ∨
        D.reachesWithinTwoOn (D.outNeighbors a) x q₁) ∧
      (∀ z ∈ D.outNeighbors a, D.nonAdjacentPair q₀ z → ¬ D.nonAdjacentPair q₁ z) := by
  obtain ⟨Q,hqs,hind,habs⟩ := D.exists_independent_absorbing_two_on (D.outNeighbors a)
  have hpair {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
      D.nonAdjacentPair x y := ⟨hne,hind x hx y hy hne,hind y hy x hx (Ne.symm hne)⟩
  have hspos : 0 < (D.outNeighbors a).card := hd.trans_le (hm a)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hspos
  obtain ⟨q₀,hq₀,_⟩ := habs v hv
  obtain ⟨u,hu,hqu⟩ := deficient_first_layer_sinkless hf hm hb (mem_outNeighbors.mp (hqs hq₀))
  obtain ⟨q₁,hq₁,huq₁⟩ := habs u hu
  have hne : q₀ ≠ q₁ := by
    intro he
    rw [← he] at huq₁
    exact not_absorbed_back hf (Or.inl hqu) huq₁
  have h01 := hpair hq₀ hq₁ hne
  have htwo : ∀ q ∈ Q, q = q₀ ∨ q = q₁ := by
    intro t ht
    by_contra! hn
    have h0t := hpair hq₀ ht (Ne.symm hn.1)
    have h1t := hpair hq₁ ht (Ne.symm hn.2)
    have hthree : ∀ j ∈ Q, j = q₀ ∨ j = q₁ ∨ j = t := by
      intro j hj
      by_contra! hn'
      exact hi q₀ q₁ t j h01 h0t (hpair hq₀ hj (Ne.symm hn'.1))
        h1t (hpair hq₁ hj (Ne.symm hn'.2.1)) (hpair ht hj (Ne.symm hn'.2.2))
    obtain ⟨w,hw,h₀,h₁,ht'⟩ := independent_first_triple_not_absorbing hf hs hi hm hb
      (mem_outNeighbors.mp (hqs hq₀)) (mem_outNeighbors.mp (hqs hq₁))
      (mem_outNeighbors.mp (hqs ht)) h01 h0t h1t
    obtain ⟨j,hj,hwj⟩ := habs w hw
    rcases hthree j hj with h | h | h
    · subst j
      exact h₀ hwj
    · subst j
      exact h₁ hwj
    · subst j
      exact ht' hwj
  have hdom : ∀ x ∈ D.outNeighbors a, D.reachesWithinTwoOn (D.outNeighbors a) x q₀ ∨
      D.reachesWithinTwoOn (D.outNeighbors a) x q₁ := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := habs x hx
    rcases htwo j hj with h | h
    · subst j
      exact Or.inl hxj
    · subst j
      exact Or.inr hxj
  refine ⟨q₀,hqs hq₀,q₁,hqs hq₁,h01,hdom,?_⟩
  intro z hz h0z h1z
  obtain ⟨w,hw,h₀,h₁,_⟩ := independent_first_triple_not_absorbing hf hs hi hm hb
    (mem_outNeighbors.mp (hqs hq₀)) (mem_outNeighbors.mp (hqs hq₁))
    (mem_outNeighbors.mp hz) h01 h0z h1z
  exact (hdom w hw).elim h₀ h₁

/-- Extending the arc set never creates an independent four-set. -/
theorem noIndependentFour_of_arc_extension {D E : Digraph V}
    (he : ∀ x y, D.Adj x y → E.Adj x y) (hi : D.noIndependentFour) : E.noIndependentFour := by
  have hdown {x y : V} (h : E.nonAdjacentPair x y) : D.nonAdjacentPair x y :=
    ⟨h.1,fun j => h.2.1 (he _ _ j),fun j => h.2.2 (he _ _ j)⟩
  intro i j k l hij hik hil hjk hjl hkl
  exact hi i j k l (hdown hij) (hdown hik) (hdown hil) (hdown hjk) (hdown hjl) (hdown hkl)

/-- Extending the arc set preserves a minimum-outdegree lower bound. -/
theorem minOutDegree_of_arc_extension {D E : Digraph V} [DecidableRel D.Adj]
    [DecidableRel E.Adj] (he : ∀ x y, D.Adj x y → E.Adj x y) {d : ℕ}
    (hm : D.HasMinOutDegree d) : E.HasMinOutDegree d := by
  intro x
  refine (hm x).trans (Finset.card_le_card ?_)
  intro y hy
  exact mem_outNeighbors.mpr (he x y (mem_outNeighbors.mp hy))

/-- Any putative counterexample, with no saturation or rooted assumptions,
extends on the original vertex set to one with a maximal independent pair
absorbing an entire out-neighborhood by paths of length at most two
whose internal vertices also lie in that out-neighborhood. -/
theorem counterexample_has_saturated_absorbing_pair [Nonempty V] (hf : ¬ D.HasCycleAtMost 4)
    (hi : D.noIndependentFour) {d : ℕ} (hd : 0 < d) (hm : D.HasMinOutDegree d)
    (hn : Fintype.card V ≤ 4*d) :
    ∃ E : Digraph V, (∀ x y, D.Adj x y → E.Adj x y) ∧ ¬ E.HasCycleAtMost 4 ∧
      E.fourSaturated ∧ ∃ a q₀ q₁, E.Adj a q₀ ∧ E.Adj a q₁ ∧ E.nonAdjacentPair q₀ q₁ ∧
        (∀ x, E.Adj a x → ∃ q, (q = q₀ ∨ q = q₁) ∧ (x = q ∨ E.Adj x q ∨
          ∃ u, E.Adj a u ∧ E.Adj x u ∧ E.Adj u q)) ∧
        (∀ z, E.Adj a z → E.nonAdjacentPair q₀ z → ¬ E.nonAdjacentPair q₁ z) := by
  classical
  obtain ⟨E,he,hf',hs⟩ := exists_four_saturation D hf
  have hi' := noIndependentFour_of_arc_extension he hi
  have hm' := minOutDegree_of_arc_extension he hm
  obtain ⟨a,ha⟩ := exists_deficient_two_layer_root hf' hn
  obtain ⟨q₀,h₀,q₁,h₁,h01,hdom,hmax⟩ :=
    exists_absorbing_pair_at_deficient_root hf' hs hi' hd hm' ha
  refine ⟨E,he,hf',hs,a,q₀,q₁,mem_outNeighbors.mp h₀,mem_outNeighbors.mp h₁,h01,?_,?_⟩
  · intro x hx
    have htrans {q : V} (h : E.reachesWithinTwoOn (E.outNeighbors a) x q) :
        x = q ∨ E.Adj x q ∨ ∃ u, E.Adj a u ∧ E.Adj x u ∧ E.Adj u q := by
      rcases h with h | h | ⟨u,hu,hxu,huq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨u,mem_outNeighbors.mp hu,hxu,huq⟩)
    rcases hdom x (mem_outNeighbors.mpr hx) with h | h
    · exact ⟨q₀,Or.inl rfl,htrans h⟩
    · exact ⟨q₁,Or.inr rfl,htrans h⟩
  · exact fun z hz => hmax z (mem_outNeighbors.mpr hz)

/-- Opposite successor packets of an internally two-absorbing pair are
disjoint and anticomplete, with no condition on vertices outside S. -/
theorem absorbing_pair_packets_neutral (hf : ¬ D.HasCycleAtMost 4) {S : Finset V}
    {q₀ q₁ x y : V} (hdom : ∀ v ∈ S, D.reachesWithinTwoOn S v q₀ ∨ D.reachesWithinTwoOn S v q₁)
    (hx : x ∈ S) (hy : y ∈ S) (h0x : D.Adj q₀ x) (h1y : D.Adj q₁ y) :
    D.nonAdjacentPair x y := by
  have hno {v : V} (hv : v ∈ S) (h0 : D.reachesInTwo q₀ v) (h1 : D.reachesInTwo q₁ v) :
      False := (hdom v hv).elim (not_absorbed_back hf h0) (not_absorbed_back hf h1)
  refine ⟨?_,?_,?_⟩
  · intro h
    subst y
    exact hno hx (Or.inl h0x) (Or.inl h1y)
  · intro h
    exact hno hy (Or.inr ⟨x,h0x,h⟩) (Or.inl h1y)
  · intro h
    exact hno hx (Or.inl h0x) (Or.inr ⟨y,h1y,h⟩)

/-- At a maximal independent pair every residual vertex, outside the two
anchors and their two successor packets, sends to an anchor. -/
theorem residual_sends_to_absorbing_pair {S : Finset V} {q₀ q₁ x : V}
    (hmax : ∀ z ∈ S, D.nonAdjacentPair q₀ z → ¬ D.nonAdjacentPair q₁ z) (hx : x ∈ S)
    (hn₀ : q₀ ≠ x) (hn₁ : q₁ ≠ x) (h0x : ¬ D.Adj q₀ x) (h1x : ¬ D.Adj q₁ x) :
    D.Adj x q₀ ∨ D.Adj x q₁ := by
  by_contra! h
  exact hmax x hx ⟨hn₀,h0x,h.1⟩ ⟨hn₁,h1x,h.2⟩

end Digraph

/-- **Unproved draft target.** A finite nonempty digraph with independence
number at most three and no directed cycle of length at most four has
strictly more than four times its minimum outdegree many vertices. -/
def FourStepIndependenceThree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    [DecidableRel D.Adj] (d : ℕ), 0 < d → ¬ D.HasCycleAtMost 4 →
    D.noIndependentFour → D.HasMinOutDegree d → 4*d < Fintype.card V

end TruthMines.CaccettaHaggkvistGirth
