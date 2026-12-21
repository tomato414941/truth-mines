module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

set_option autoImplicit false

@[expose] public section

namespace TruthMines.CartesianJoin

variable {X A B : Type*} [DecidableEq X]

private theorem diagonal_common_in {U V W : Finset X} {n : ℕ}
    (hW : W.card = n) (hU : (U ∩ W).card = n - 1)
    (hV : (V ∩ W).card = n - 1) (hUV : (U ∩ V).card ≤ n - 2) :
    U ∩ V ⊆ W := by
  let P := U ∩ W
  let Q := V ∩ W
  have hPU : P ⊆ U := Finset.inter_subset_left
  have hQV : Q ⊆ V := Finset.inter_subset_left
  have hPQ : P ∩ Q ⊆ U ∩ V := Finset.inter_subset_inter hPU hQV
  have hUnion : P ∪ Q ⊆ W := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hn := Finset.card_le_card hUnion
  have hc := Finset.card_union_add_card_inter P Q
  have hp : P.card = n-1 := hU
  have hq : Q.card = n-1 := hV
  have hEq : P ∩ Q = U ∩ V := Finset.eq_of_subset_of_card_le hPQ (by omega)
  rw [← hEq]
  exact Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_right

/-- In a chordless square of equal-sized facets, opposite ridge moves
omit the same vertex label. -/
theorem square_parallel_omission {P Q R S : Finset X} {n : ℕ}
    (hP : P.card = n) (hR : R.card = n)
    (hPQ : (P ∩ Q).card = n - 1) (hPR : (P ∩ R).card = n - 1)
    (hQS : (Q ∩ S).card = n - 1) (hRS : (R ∩ S).card = n - 1)
    (hPS : (P ∩ S).card ≤ n - 2) (hQR : (Q ∩ R).card ≤ n - 2)
    (hQ : Q.card = n) (hS : S.card = n) (hn : 2 ≤ n) :
    P \ Q = R \ S := by
  have hA : Q ∩ R ⊆ P := diagonal_common_in hP
    (by simpa only [Finset.inter_comm Q P] using hPQ)
    (by simpa only [Finset.inter_comm R P] using hPR) hQR
  have hB : Q ∩ R ⊆ S := diagonal_common_in hS hQS hRS hQR
  have hC : P ∩ S ⊆ Q := diagonal_common_in hQ hPQ
    (by simpa only [Finset.inter_comm S Q] using hQS) hPS
  have hD : P ∩ S ⊆ R := diagonal_common_in hR hPR
    (by simpa only [Finset.inter_comm S R] using hRS) hPS
  have hDiag : P ∩ S = Q ∩ R := Finset.eq_of_subset_of_card_le
    (Finset.subset_inter hC hD) (Finset.card_le_card (Finset.subset_inter hA hB))
  have hcPQ : (P \ Q).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm Q P,hPQ]; omega
  have hcPR : (P \ R).card = 1 := by rw [Finset.card_sdiff,hP,Finset.inter_comm R P,hPR]; omega
  have hcRS : (R \ S).card = 1 := by rw [Finset.card_sdiff,hR,Finset.inter_comm S R,hRS]; omega
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcPQ,hcRS])
  intro x hx
  have hp := Finset.mem_sdiff.mp hx
  have hxr : x ∈ R := by
    by_contra h
    have hx' : x ∈ P \ R := Finset.mem_sdiff.mpr ⟨hp.1,h⟩
    have heQ : P \ Q = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by simp [hcPQ])
    have heR : P \ R = {x} := by
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx') (by simp [hcPR])
    have hsub : P.erase x ⊆ Q ∩ R := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · by_contra hq
        have hh := Finset.mem_sdiff.mpr ⟨hy,hq⟩
        simp [heQ,hne] at hh
      · by_contra hr
        have hh := Finset.mem_sdiff.mpr ⟨hy,hr⟩
        simp [heR,hne] at hh
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp.1,hP] at hcard
    omega
  refine Finset.mem_sdiff.mpr ⟨hxr,?_⟩
  intro hxs
  apply hp.2
  have hh : x ∈ P ∩ S := Finset.mem_inter.mpr ⟨hp.1,hxs⟩
  rw [hDiag] at hh
  exact (Finset.mem_inter.mp hh).1

/-- Product adjacency on the coordinate set of facets. -/
def productAdj (G : SimpleGraph A) (H : SimpleGraph B) (u v : A × B) : Prop :=
  (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ H.Adj u.2 v.2)

private theorem eq_on_connected {Y Z : Type*} (G : SimpleGraph Y) (hc : G.Connected)
    (f : Y → Z) (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b) (a b : Y) : f a = f b := by
  obtain ⟨w⟩ := hc a b
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

/-- Cartesian factorization of the facet-ridge graph forces a join
decomposition on disjoint label sets. The last premise says that every
ridge has a second facet, as in a closed simplicial pseudomanifold. -/
theorem cartesian_facets_split (G : SimpleGraph A) (H : SimpleGraph B)
    (hG : G.Connected) (hH : H.Connected)
    (a₀ : A) (b₀ : B) (n : ℕ) (hn : 2 ≤ n)
    (T : A × B → Finset X) (hT : Function.Injective T)
    (hs : ∀ u, (T u).card = n)
    (hadj : ∀ u v, u ≠ v → ((T u ∩ T v).card = n - 1 ↔ productAdj G H u v))
    (hclosed : ∀ u x, x ∈ T u → ∃ v, u ≠ v ∧ (T u).erase x ⊆ T v) :
    ∃! F : (A → Finset X) × (B → Finset X),
      Function.Injective F.1 ∧ Function.Injective F.2 ∧
      ∀ a b, Disjoint (F.1 a) (F.2 b) ∧ T (a,b) = F.1 a ∪ F.2 b := by
  classical
  have hSmall (u v : A × B) (h : u ≠ v) : (T u ∩ T v).card ≤ n - 1 := by
    have hle : (T u ∩ T v).card ≤ n := by
      simpa only [hs] using Finset.card_le_card (Finset.inter_subset_left : T u ∩ T v ⊆ T u)
    have hne : (T u ∩ T v).card ≠ n := by
      intro e
      apply h
      apply hT
      have eu : T u ∩ T v = T u := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [e,hs])
      have ev : T u ∩ T v = T v := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [e,hs])
      exact eu.symm.trans ev
    omega
  have hDiag (u v : A × B) (h : u ≠ v) (hh : ¬ productAdj G H u v) :
      (T u ∩ T v).card ≤ n - 2 := by
    have hle := hSmall u v h
    have hne : (T u ∩ T v).card ≠ n - 1 := fun e => hh ((hadj u v h).mp e)
    omega
  have hHoriz (a a' : A) (b : B) (h : G.Adj a a') :
      (T (a,b) ∩ T (a',b)).card = n - 1 :=
    (hadj _ _ (fun e => h.ne (congrArg Prod.fst e))).mpr (Or.inl ⟨h,rfl⟩)
  have hVert (a : A) (b b' : B) (h : H.Adj b b') :
      (T (a,b) ∩ T (a,b')).card = n - 1 :=
    (hadj _ _ (fun e => h.ne (congrArg Prod.snd e))).mpr (Or.inr ⟨rfl,h⟩)
  have hD (a a' : A) (b b' : B) (ha : a ≠ a') (hb : b ≠ b') :
      (T (a,b) ∩ T (a',b')).card ≤ n - 2 := by
    apply hDiag _ _ (fun e => ha (congrArg Prod.fst e))
    rintro (⟨_,e⟩ | ⟨e,_⟩)
    · exact hb e
    · exact ha e
  have hOne (a a' : A) (b b' : B) (ha : G.Adj a a') (hb : H.Adj b b') :
      T (a,b) \ T (a',b) = T (a,b') \ T (a',b') :=
    square_parallel_omission (hs _) (hs _) (hHoriz _ _ _ ha) (hVert _ _ _ hb)
      (hVert _ _ _ hb) (hHoriz _ _ _ ha) (hD _ _ _ _ ha.ne hb.ne)
      (hD _ _ _ _ (fun h => ha.ne h.symm) hb.ne) (hs _) (hs _) hn
  have hTwo (a a' : A) (b b' : B) (ha : G.Adj a a') (hb : H.Adj b b') :
      T (a,b) \ T (a,b') = T (a',b) \ T (a',b') :=
    square_parallel_omission (hs _) (hs _) (hVert _ _ _ hb) (hHoriz _ _ _ ha)
      (hHoriz _ _ _ ha) (hVert _ _ _ hb) (hD _ _ _ _ ha.ne hb.ne)
      (hD _ _ _ _ ha.ne (fun h => hb.ne h.symm)) (hs _) (hs _) hn
  let P' (a : A) (b : B) := (T (a,b)).filter (fun x => ∃ a', G.Adj a a' ∧ x ∉ T (a',b))
  let Q' (a : A) (b : B) := (T (a,b)).filter (fun x => ∃ b', H.Adj b b' ∧ x ∉ T (a,b'))
  have hPconst (a : A) (b b' : B) (hb : H.Adj b b') : P' a b = P' a b' := by
    ext x
    simp only [P',Finset.mem_filter]
    constructor
    · rintro ⟨hx,a',ha,hnx⟩
      have he : x ∈ T (a,b) \ T (a',b) := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
      rw [hOne _ _ _ _ ha hb] at he
      exact ⟨(Finset.mem_sdiff.mp he).1,a',ha,(Finset.mem_sdiff.mp he).2⟩
    · rintro ⟨hx,a',ha,hnx⟩
      have he : x ∈ T (a,b') \ T (a',b') := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
      rw [← hOne _ _ _ _ ha hb] at he
      exact ⟨(Finset.mem_sdiff.mp he).1,a',ha,(Finset.mem_sdiff.mp he).2⟩
  have hQconst (a a' : A) (b : B) (ha : G.Adj a a') : Q' a b = Q' a' b := by
    ext x
    simp only [Q',Finset.mem_filter]
    constructor
    · rintro ⟨hx,b',hb,hnx⟩
      have he : x ∈ T (a,b) \ T (a,b') := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
      rw [hTwo _ _ _ _ ha hb] at he
      exact ⟨(Finset.mem_sdiff.mp he).1,b',hb,(Finset.mem_sdiff.mp he).2⟩
    · rintro ⟨hx,b',hb,hnx⟩
      have he : x ∈ T (a',b) \ T (a',b') := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
      rw [← hTwo _ _ _ _ ha hb] at he
      exact ⟨(Finset.mem_sdiff.mp he).1,b',hb,(Finset.mem_sdiff.mp he).2⟩
  have hSplit (a : A) (b : B) : Disjoint (P' a b) (Q' a b) ∧ T (a,b) = P' a b ∪ Q' a b := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxt,a',ha,hnotA⟩ := Finset.mem_filter.mp hx
      obtain ⟨_,b',hb,hnotB⟩ := Finset.mem_filter.mp hy
      have hA : T (a,b) \ T (a',b) = {x} := by
        symm
        exact Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hxt,hnotA⟩)) (by
            rw [Finset.card_sdiff,hs,Finset.inter_comm (T (a',b)),hHoriz _ _ _ ha,Finset.card_singleton]
            omega)
      have hB' : T (a,b) \ T (a,b') = {x} := by
        symm
        exact Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hxt,hnotB⟩)) (by
            rw [Finset.card_sdiff,hs,Finset.inter_comm (T (a,b')),hVert _ _ _ hb,Finset.card_singleton]
            omega)
      have hsub : (T (a,b)).erase x ⊆ T (a',b) ∩ T (a,b') := by
        intro y hy
        obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_inter.mpr ⟨?_,?_⟩
        · by_contra h
          have hh := Finset.mem_sdiff.mpr ⟨hy,h⟩
          simp [hA,hne] at hh
        · by_contra h
          have hh := Finset.mem_sdiff.mpr ⟨hy,h⟩
          simp [hB',hne] at hh
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxt,hs] at hcard
      have hsmall := hD a' a b b' (fun h => ha.ne h.symm) hb.ne
      omega
    · ext x
      constructor
      · intro hx
        obtain ⟨u,hu,hsub⟩ := hclosed (a,b) x hx
        have hcard := Finset.card_le_card (Finset.subset_inter (Finset.erase_subset x (T (a,b))) hsub)
        rw [Finset.card_erase_of_mem hx,hs] at hcard
        have hh : (T (a,b) ∩ T u).card = n - 1 := Nat.le_antisymm (hSmall _ _ hu) hcard
        have hnT : x ∉ T u := by
          intro hx'
          have hTsub : T (a,b) ⊆ T u := by
            intro y hy
            by_cases he : y = x
            · simpa only [he] using hx'
            · exact hsub (Finset.mem_erase.mpr ⟨he,hy⟩)
          exact hu (hT (Finset.eq_of_subset_of_card_le hTsub (by rw [hs,hs])))
        rcases (hadj _ _ hu).mp hh with ⟨hu1,hu2⟩ | ⟨hu1,hu2⟩
        · have hpair : u = (u.1,b) := Prod.ext rfl hu2.symm
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,u.1,hu1,hpair ▸ hnT⟩))
        · have hpair : u = (a,u.2) := Prod.ext hu1.symm rfl
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,u.2,hu2,hpair ▸ hnT⟩))
      · intro h
        rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).1
  let P (a : A) := P' a b₀
  let Q (b : B) := Q' a₀ b
  have hPQ (a : A) (b : B) : Disjoint (P a) (Q b) ∧ T (a,b) = P a ∪ Q b := by
    change Disjoint (P' a b₀) (Q' a₀ b) ∧ T (a,b) = P' a b₀ ∪ Q' a₀ b
    rw [eq_on_connected H hH (P' a) (hPconst a) b₀ b,
      eq_on_connected G hG (fun a => Q' a b) (fun ⦃a₁ a₂⦄ h => hQconst a₁ a₂ b h) a₀ a]
    exact hSplit a b
  refine ⟨⟨P,Q⟩,⟨?_,?_,hPQ⟩,?_⟩
  · intro a a' he
    change P a = P a' at he
    have hh := (hPQ a b₀).2
    rw [he, ← (hPQ a' b₀).2] at hh
    exact congrArg Prod.fst (hT hh)
  · intro b b' he
    change Q b = Q b' at he
    have hh := (hPQ a₀ b).2
    rw [he, ← (hPQ a₀ b').2] at hh
    exact congrArg Prod.snd (hT hh)


  · rintro ⟨R,S⟩ ⟨_,_,hRS⟩
    have hsubP (a : A) : P a ⊆ R a := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      obtain ⟨a',_,hnx⟩ := h.2
      have hmem := h.1
      rw [(hRS a b₀).2] at hmem
      apply (Finset.mem_union.mp hmem).resolve_right
      intro hr
      apply hnx
      rw [(hRS a' b₀).2]
      exact Finset.mem_union.mpr (Or.inr hr)
    have hsubQ (b : B) : Q b ⊆ S b := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      obtain ⟨b',_,hnx⟩ := h.2
      have hmem := h.1
      rw [(hRS a₀ b).2] at hmem
      apply (Finset.mem_union.mp hmem).resolve_left
      intro hr
      apply hnx
      rw [(hRS a₀ b').2]
      exact Finset.mem_union.mpr (Or.inl hr)
    refine Prod.ext (funext fun a => Finset.Subset.antisymm ?_ (hsubP a))
      (funext fun b => Finset.Subset.antisymm ?_ (hsubQ b))
    · intro x hx
      have hm : x ∈ T (a,b₀) := by
        rw [(hRS a b₀).2]
        exact Finset.mem_union.mpr (Or.inl hx)
      rw [(hPQ a b₀).2] at hm
      exact (Finset.mem_union.mp hm).resolve_right
        (fun h => Finset.disjoint_left.mp (hRS a b₀).1 hx (hsubQ b₀ h))
    · intro x hx
      have hm : x ∈ T (a₀,b) := by
        rw [(hRS a₀ b).2]
        exact Finset.mem_union.mpr (Or.inr hx)
      rw [(hPQ a₀ b).2] at hm
      exact (Finset.mem_union.mp hm).resolve_left
        (fun h => Finset.disjoint_left.mp (hRS a₀ b).1 (hsubP a₀ h) hx)

/-- For a Cartesian splitting, the factor on one side is exactly the link
of each facet of the other factor. Faces are finite subsets of facets. -/
theorem first_factor_link {n : ℕ} (T : A × B → Finset X)
    (P : A → Finset X) (Q : B → Finset X)
    (hs : ∀ u, (T u).card = n)
    (hSplit : ∀ a b, Disjoint (P a) (Q b) ∧ T (a,b) = P a ∪ Q b)
    (b : B) (e : Finset X) :
    (∃ a, e ⊆ P a) ↔ Disjoint (Q b) e ∧ ∃ u, Q b ∪ e ⊆ T u := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨Finset.disjoint_left.mpr (fun _ hq he =>
      Finset.disjoint_left.mp (hSplit a b).1 (ha he) hq), ⟨(a,b),?_⟩⟩
    rw [(hSplit a b).2]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (ha h))
  · rintro ⟨hd,⟨⟨a,b'⟩,hsub⟩⟩
    have hB : (P a).card + (Q b).card = n := by
      rw [← Finset.card_union_of_disjoint (hSplit a b).1,← (hSplit a b).2,hs]
    have hB' : (P a).card + (Q b').card = n := by
      rw [← Finset.card_union_of_disjoint (hSplit a b').1,← (hSplit a b').2,hs]
    rw [(hSplit a b').2] at hsub
    have hIn : Q b ⊆ Q b' := by
      intro x hx
      exact (Finset.mem_union.mp (hsub (Finset.mem_union.mpr (Or.inl hx)))).resolve_left
        (fun hp => Finset.disjoint_left.mp (hSplit a b).1 hp hx)
    have heq : Q b = Q b' := Finset.eq_of_subset_of_card_le hIn (by omega)
    refine ⟨a,?_⟩
    intro x hx
    exact (Finset.mem_union.mp (hsub (Finset.mem_union.mpr (Or.inr hx)))).resolve_right
      (fun hq => Finset.disjoint_left.mp hd (heq.symm ▸ hq) hx)

/-- Marked factor adjacency is inherited from its Cartesian direction. -/
theorem split_factor_adjacency (G : SimpleGraph A) (H : SimpleGraph B)
    (T : A × B → Finset X) (P : A → Finset X) (Q : B → Finset X) (n : ℕ)
    (hn : 1 ≤ n) (hs : ∀ u, (T u).card = n)
    (hSplit : ∀ a b, Disjoint (P a) (Q b) ∧ T (a,b) = P a ∪ Q b)
    (hadj : ∀ u v, u ≠ v → ((T u ∩ T v).card = n - 1 ↔ productAdj G H u v))
    (a a' : A) (b : B) (hne : a ≠ a') :
    (P a ∩ P a').card + 1 = (P a).card ↔ G.Adj a a' := by
  classical
  have hcard : (P a).card + (Q b).card = n := by
    rw [← Finset.card_union_of_disjoint (hSplit a b).1,← (hSplit a b).2,hs]
  have hinter : T (a,b) ∩ T (a',b) = (P a ∩ P a') ∪ Q b := by
    rw [(hSplit a b).2, (hSplit a' b).2]
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  have hsub : P a ∩ P a' ⊆ P a := Finset.inter_subset_left
  have hdis : Disjoint (P a ∩ P a') (Q b) := Finset.disjoint_left.mpr
    (fun _ hp hq => Finset.disjoint_left.mp (hSplit a b).1 (hsub hp) hq)
  have hmain := hadj (a,b) (a',b) (fun e => hne (congrArg Prod.fst e))
  rw [hinter,Finset.card_union_of_disjoint hdis] at hmain
  have hp : productAdj G H (a,b) (a',b) ↔ G.Adj a a' := by
    simp [productAdj,hne]
  rw [hp] at hmain
  constructor
  · intro h
    exact hmain.mp (by omega)
  · intro h
    have hh := hmain.mpr h
    omega

#print axioms cartesian_facets_split
#print axioms first_factor_link
#print axioms split_factor_adjacency

end TruthMines.CartesianJoin
