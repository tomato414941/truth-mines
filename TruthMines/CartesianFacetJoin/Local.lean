module

public import TruthMines.CartesianFacetJoin.Squares

set_option autoImplicit false

@[expose] public section

namespace TruthMines.CartesianJoin

variable {V X : Type*} [DecidableEq X]

/-- A local two-direction condition: every mixed angle extends to a
chordless square with matching opposite directions. -/
def MixedSquares (R B G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w⦄, R.Adj u v → B.Adj v w →
    ∃ z, B.Adj u z ∧ R.Adj z w ∧ u ≠ w ∧ v ≠ z ∧ ¬ G.Adj u w ∧ ¬ G.Adj v z

private theorem walk_labels {Y : Type*} (G : SimpleGraph V) (f : V → Y)
    (h : ∀ ⦃u v⦄, G.Adj u v → f u = f v)
    {u v : V} (w : G.Walk u v) : f u = f v := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

private theorem commute_blue (R B G : SimpleGraph V) (hmix : MixedSquares R B G)
    {v w : V} (r : R.Walk v w) {u : V} (b : B.Adj u v) :
    ∃ z, Nonempty (R.Walk u z) ∧ B.Adj z w := by
  induction r generalizing u with
  | nil => exact ⟨u, ⟨.nil⟩, b⟩
  | cons e _ ih =>
    obtain ⟨y, hyB, hyR, _, _, _, _⟩ := hmix (e.symm) (b.symm)
    obtain ⟨z,⟨hz⟩,hzB⟩ := ih (hyB.symm)
    exact ⟨z,⟨.cons (hyR.symm) hz⟩,hzB⟩

private theorem normal_walk (R B G : SimpleGraph V) (hmix : MixedSquares R B G)
    (hcover : ∀ ⦃u v⦄, G.Adj u v ↔ R.Adj u v ∨ B.Adj u v)
    {u v : V} (w : G.Walk u v) :
    ∃ z, Nonempty (R.Walk u z) ∧ Nonempty (B.Walk z v) := by
  induction w with
  | nil => exact ⟨_, ⟨.nil⟩, ⟨.nil⟩⟩
  | cons e _ ih =>
    obtain ⟨z,⟨r⟩,⟨b⟩⟩ := ih
    rcases hcover.mp e with h | h
    · exact ⟨z,⟨.cons h r⟩,⟨b⟩⟩
    · obtain ⟨s,⟨rr⟩,bb⟩ := commute_blue R B G hmix r h
      exact ⟨s,⟨rr⟩,⟨.cons bb b⟩⟩

/-- A local mixed-square condition forces an actual join, not merely a
local partition. The two families below combine in all pairs, and their
global sets of vertex labels are disjoint. -/
theorem local_mixed_squares_force_join
    (R B G : SimpleGraph V) (hG : G.Connected)
    (hcover : ∀ ⦃u v⦄, G.Adj u v ↔ R.Adj u v ∨ B.Adj u v)
    (hmix : MixedSquares R B G)
    (n : ℕ) (hn : 2 ≤ n)
    (T : V → Finset X) (hT : Function.Injective T)
    (hs : ∀ u, (T u).card = n)
    (hadj : ∀ u v, u ≠ v → ((T u ∩ T v).card = n - 1 ↔ G.Adj u v))
    (hclosed : ∀ u x, x ∈ T u → ∃ v, u ≠ v ∧ (T u).erase x ⊆ T v) :
    ∃ P Q : V → Finset X,
      (∀ u, T u = P u ∪ Q u) ∧
      (∀ u v, Disjoint (P u) (Q v)) ∧
      (∀ ⦃u v⦄, R.Adj u v → Q u = Q v) ∧
      (∀ ⦃u v⦄, B.Adj u v → P u = P v) ∧
      ∀ u v, ∃ w, P w = P u ∧ Q w = Q v := by
  classical
  have hSmall (u v : V) (h : u ≠ v) : (T u ∩ T v).card ≤ n - 1 := by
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
  have hDiag (u v : V) (h : u ≠ v) (hh : ¬ G.Adj u v) :
      (T u ∩ T v).card ≤ n - 2 := by
    have hle := hSmall u v h
    have hne : (T u ∩ T v).card ≠ n - 1 := fun e => hh ((hadj u v h).mp e)
    omega
  have hSide {u v : V} (h : G.Adj u v) : (T u ∩ T v).card = n - 1 :=
    (hadj _ _ h.ne).mpr h
  have hRed {u v : V} (h : R.Adj u v) : (T u ∩ T v).card = n - 1 :=
    hSide (hcover.mpr (Or.inl h))
  have hBlue {u v : V} (h : B.Adj u v) : (T u ∩ T v).card = n - 1 :=
    hSide (hcover.mpr (Or.inr h))
  have ports {s t u : V} (hr : R.Adj s t) (hb : B.Adj t u) :
      ∃ w, B.Adj s w ∧ R.Adj w u ∧
        T t \ T u = T s \ T w ∧ T t \ T s = T u \ T w := by
    obtain ⟨w,hwB,hwR,hsu,htw,hnsu,hntw⟩ := hmix hr hb
    have h1 := hDiag _ _ htw hntw
    have h2 := hDiag _ _ hsu hnsu
    have h3 : (T u ∩ T s).card ≤ n - 2 := by simpa only [Finset.inter_comm] using h2
    refine ⟨w,hwB,hwR,?_ ,?_⟩
    · exact square_parallel_omission (hs _) (hs _) (hBlue hb) (hRed (hr.symm))
        (hRed (hwR.symm)) (hBlue hwB) h1 h3 (hs _) (hs _) hn
    · exact square_parallel_omission (hs _) (hs _) (hRed (hr.symm)) (hBlue hb)
        (hBlue hwB) (hRed (hwR.symm)) h1 h2 (hs _) (hs _) hn
  let P (t : V) := (T t).filter (fun x => ∃ u, R.Adj t u ∧ x ∉ T u)
  let Q (t : V) := (T t).filter (fun x => ∃ u, B.Adj t u ∧ x ∉ T u)
  have hP' {t s : V} (h : B.Adj t s) : P t ⊆ P s := by
    intro x hx
    obtain ⟨ht,u,hu,hnu⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,_,hws,_,hp⟩ := ports (hu.symm) h
    have hh : x ∈ T t \ T u := Finset.mem_sdiff.mpr ⟨ht,hnu⟩
    rw [hp] at hh
    obtain ⟨hS,hW⟩ := Finset.mem_sdiff.mp hh
    exact Finset.mem_filter.mpr ⟨hS,w,hws.symm,hW⟩
  have hQ' {t s : V} (h : R.Adj t s) : Q t ⊆ Q s := by
    intro x hx
    obtain ⟨ht,u,hu,hnu⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,hsw,_,hp,_⟩ := ports (h.symm) hu
    have hh : x ∈ T t \ T u := Finset.mem_sdiff.mpr ⟨ht,hnu⟩
    rw [hp] at hh
    obtain ⟨hS,hW⟩ := Finset.mem_sdiff.mp hh
    exact Finset.mem_filter.mpr ⟨hS,w,hsw,hW⟩
  have hP ⦃t s : V⦄ (h : B.Adj t s) : P t = P s :=
    Finset.Subset.antisymm (hP' h) (hP' (h.symm))
  have hQ ⦃t s : V⦄ (h : R.Adj t s) : Q t = Q s :=
    Finset.Subset.antisymm (hQ' h) (hQ' (h.symm))
  have hc (t : V) : T t = P t ∪ Q t := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,hsub⟩ := hclosed t x hx
      have hcard := Finset.card_le_card (Finset.subset_inter (Finset.erase_subset x (T t)) hsub)
      rw [Finset.card_erase_of_mem hx,hs] at hcard
      have hh := Nat.le_antisymm (hSmall t u hu) hcard
      have hnot : x ∉ T u := by
        intro h
        apply hu
        apply hT
        have hh' : T t ⊆ T u := by
          intro y hy
          by_cases e : y = x
          · simpa only [e] using h
          · exact hsub (Finset.mem_erase.mpr ⟨e,hy⟩)
        exact Finset.eq_of_subset_of_card_le hh' (by rw [hs,hs])
      rcases hcover.mp ((hadj _ _ hu).mp hh) with hr | hb
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,u,hr,hnot⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,u,hb,hnot⟩))
    · intro h
      rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).1
  have hd (t : V) : Disjoint (P t) (Q t) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨ht,s,hsR,hsx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,u,huB,hux⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,_,_,hsu,_,hnsu,_⟩ := hmix (hsR.symm) huB
    have hs1 : T t \ T s = {x} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨ht,hsx⟩)) ?_
      rw [Finset.card_sdiff,hs,Finset.inter_comm (T s),hRed hsR,Finset.card_singleton]
      omega
    have hu1 : T t \ T u = {x} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨ht,hux⟩)) ?_
      rw [Finset.card_sdiff,hs,Finset.inter_comm (T u),hBlue huB,Finset.card_singleton]
      omega
    have hh : (T t).erase x ⊆ T s ∩ T u := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · by_contra h
        have h' := Finset.mem_sdiff.mpr ⟨hy,h⟩
        simp [hs1,hne] at h'
      · by_contra h
        have h' := Finset.mem_sdiff.mpr ⟨hy,h⟩
        simp [hu1,hne] at h'
    have hcard := Finset.card_le_card hh
    rw [Finset.card_erase_of_mem ht,hs] at hcard
    have hsmall := hDiag _ _ hsu hnsu
    omega
  have hall (u v : V) : ∃ w, P w = P u ∧ Q w = Q v := by
    obtain ⟨w⟩ := hG v u
    obtain ⟨s,⟨r⟩,⟨b⟩⟩ := normal_walk R B G hmix hcover w
    exact ⟨s,walk_labels B P hP b,(walk_labels R Q hQ r).symm⟩
  refine ⟨P,Q,hc,?_,hQ,hP,hall⟩
  intro u v
  obtain ⟨w,hP',hQ'⟩ := hall u v
  rw [← hP', ← hQ']
  exact hd w

/-- The marked facet graph on a family of faces; the symmetric definition
also makes sense before uniform facet size is established. -/
def familyGraph (F : Set (Finset X)) : SimpleGraph ↑F where
  Adj p q := p ≠ q ∧ (p.val ∩ q.val).card + 1 = p.val.card ∧
    (p.val ∩ q.val).card + 1 = q.val.card
  symm := ⟨by
    rintro p q ⟨hne,hp,hq⟩
    exact ⟨fun h => hne h.symm,
      by simpa only [Finset.inter_comm] using hq,
      by simpa only [Finset.inter_comm] using hp⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If mixed adjacencies commute across induced squares, the given
simplicial facet graph is an actual Cartesian product, with its two
edge classes as the coordinate directions. -/
theorem local_mixed_squares_give_cartesian_coordinates
    (R B G : SimpleGraph V) (hG : G.Connected)
    (hcover : ∀ ⦃u v⦄, G.Adj u v ↔ R.Adj u v ∨ B.Adj u v)
    (hmix : MixedSquares R B G)
    (n : ℕ) (hn : 2 ≤ n)
    (T : V → Finset X) (hT : Function.Injective T)
    (hs : ∀ u, (T u).card = n)
    (hadj : ∀ u v, u ≠ v → ((T u ∩ T v).card = n - 1 ↔ G.Adj u v))
    (hclosed : ∀ u x, x ∈ T u → ∃ v, u ≠ v ∧ (T u).erase x ⊆ T v) :
    ∃ (F J : Set (Finset X)) (e : V ≃ ↑F × ↑J),
      (∀ t, T t = (e t).1.val ∪ (e t).2.val) ∧
      (∀ p : ↑F, ∀ q : ↑J, Disjoint p.val q.val) ∧
      (∀ u v, G.Adj u v ↔ productAdj (familyGraph F) (familyGraph J) (e u) (e v)) ∧
      (∀ ⦃u v⦄, R.Adj u v → (e u).2 = (e v).2) ∧
      (∀ ⦃u v⦄, B.Adj u v → (e u).1 = (e v).1) := by
  obtain ⟨P,Q,hTcov,hd,hqr,hpb,hall⟩ :=
    local_mixed_squares_force_join R B G hG hcover hmix n hn T hT hs hadj hclosed
  let f (v : V) : ↑(Set.range P) × ↑(Set.range Q) :=
    (⟨P v,⟨v,rfl⟩⟩,⟨Q v,⟨v,rfl⟩⟩)
  have hfi : Function.Injective f := by
    intro u v h
    apply hT
    rw [hTcov u,hTcov v]
    exact congrArg₂ (· ∪ ·)
      (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)
  have hfs : Function.Surjective f := by
    rintro ⟨⟨_,⟨u,rfl⟩⟩,⟨_,⟨v,rfl⟩⟩⟩
    obtain ⟨w,hP,hQ⟩ := hall u v
    exact ⟨w,Prod.ext (Subtype.ext hP) (Subtype.ext hQ)⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  have hc (u : V) : (P u).card + (Q u).card = n := by
    rw [← Finset.card_union_of_disjoint (hd u u),← hTcov u,hs]
  have hcp (u v : V) : (P u).card = (P v).card := by
    obtain ⟨w,hwP,hwQ⟩ := hall u v
    have h := hc w
    rw [hwP,hwQ] at h
    have hv := hc v
    omega
  have hcq (u v : V) : (Q u).card = (Q v).card := by
    have h := hc u
    have h' := hc v
    have hh := hcp u v
    omega
  have hIp (u v : V) (hQ : Q u = Q v) :
      (T u ∩ T v).card = (P u ∩ P v).card + (Q u).card := by
    have h : T u ∩ T v = (P u ∩ P v) ∪ Q u := by
      rw [hTcov u,hTcov v,← hQ]
      ext x
      simp only [Finset.mem_union,Finset.mem_inter]
      tauto
    rw [h,Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun _ hu hv =>
      Finset.disjoint_left.mp (hd u u) (Finset.mem_inter.mp hu).1 hv)
  have hIq (u v : V) (hP : P u = P v) :
      (T u ∩ T v).card = (Q u ∩ Q v).card + (P u).card := by
    have h : T u ∩ T v = (Q u ∩ Q v) ∪ P u := by
      rw [hTcov u,hTcov v,← hP]
      ext x
      simp only [Finset.mem_union,Finset.mem_inter]
      tauto
    rw [h,Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun _ hu hv =>
      Finset.disjoint_left.mp (hd u u) hv (Finset.mem_inter.mp hu).1)
  refine ⟨Set.range P,Set.range Q,e,hTcov,?_,?_ ,
    (fun ⦃u v⦄ h => Subtype.ext (hqr (u:=u) (v:=v) h)),
    (fun ⦃u v⦄ h => Subtype.ext (hpb (u:=u) (v:=v) h))⟩
  · rintro ⟨_,⟨u,rfl⟩⟩ ⟨_,⟨v,rfl⟩⟩
    exact hd u v
  · intro u v
    change G.Adj u v ↔ productAdj _ _ (f u) (f v)
    constructor
    · intro h
      have hcT := (hadj _ _ h.ne).mpr h
      rcases hcover.mp h with hr | hb
      · have hQ := hqr hr
        have hne : (f u).1 ≠ (f v).1 := by
          intro hP
          apply h.ne
          exact hfi (Prod.ext hP (Subtype.ext hQ))
        have hI := hIp u v hQ
        have hsum := hc u
        have he := hcp u v
        refine Or.inl ⟨⟨hne,?_ ,?_⟩,Subtype.ext hQ⟩
        · change (P u ∩ P v).card + 1 = (P u).card
          omega
        · change (P u ∩ P v).card + 1 = (P v).card
          omega
      · have hP := hpb hb
        have hne : (f u).2 ≠ (f v).2 := by
          intro hQ
          apply h.ne
          exact hfi (Prod.ext (Subtype.ext hP) hQ)
        have hI := hIq u v hP
        have hsum := hc u
        have he := hcq u v
        refine Or.inr ⟨Subtype.ext hP,⟨hne,?_ ,?_⟩⟩
        · change (Q u ∩ Q v).card + 1 = (Q u).card
          omega
        · change (Q u ∩ Q v).card + 1 = (Q v).card
          omega
    · rintro (⟨⟨hne,hF,_⟩,hQ⟩ | ⟨hP,⟨hne,hJ,_⟩⟩)
      · apply (hadj _ _ (fun he => hne (congrArg (fun t => (f t).1) he))).mp
        have hI := hIp u v (congrArg Subtype.val hQ)
        have hsum := hc u
        change (P u ∩ P v).card + 1 = (P u).card at hF
        omega
      · apply (hadj _ _ (fun he => hne (congrArg (fun t => (f t).2) he))).mp
        have hI := hIq u v (congrArg Subtype.val hP)
        have hsum := hc u
        change (Q u ∩ Q v).card + 1 = (Q u).card at hJ
        omega

#print axioms local_mixed_squares_force_join
#print axioms local_mixed_squares_give_cartesian_coordinates

end TruthMines.CartesianJoin
