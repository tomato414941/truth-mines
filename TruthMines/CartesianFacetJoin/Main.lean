module

public import TruthMines.CartesianFacetJoin.Local

set_option autoImplicit false

@[expose] public section

namespace TruthMines.CartesianJoin

variable {X A B : Type*} [DecidableEq X]

private theorem eq_on_connected {Y Z : Type*} (G : SimpleGraph Y) (hc : G.Connected)
    (f : Y → Z) (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b) (a b : Y) : f a = f b := by
  obtain ⟨w⟩ := hc a b
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

private def horizontal (G : SimpleGraph A) : SimpleGraph (A × B) where
  Adj u v := G.Adj u.1 v.1 ∧ u.2 = v.2
  symm := ⟨by rintro u v ⟨h,e⟩; exact ⟨h.symm,e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def vertical (H : SimpleGraph B) : SimpleGraph (A × B) where
  Adj u v := u.1 = v.1 ∧ H.Adj u.2 v.2
  symm := ⟨by rintro u v ⟨h,e⟩; exact ⟨h.symm,e.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- Cartesian factorization of the facet-ridge graph forces a unique join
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
  let R : SimpleGraph (A × B) := horizontal G
  let B' : SimpleGraph (A × B) := vertical H
  let K : SimpleGraph (A × B) := R ⊔ B'
  have hcover ⦃u v : A × B⦄ : K.Adj u v ↔ R.Adj u v ∨ B'.Adj u v := SimpleGraph.sup_adj R B' u v
  have hProd (u v : A × B) : K.Adj u v ↔ productAdj G H u v := hcover (u:=u) (v:=v)
  let homLeft (b : B) : G →g K :=
    { toFun := fun a => (a,b)
      map_rel' := fun h => hcover.mpr (Or.inl ⟨h,rfl⟩) }
  let homRight (a : A) : H →g K :=
    { toFun := fun b => (a,b)
      map_rel' := fun h => hcover.mpr (Or.inr ⟨rfl,h⟩) }
  have hc : K.Connected := by
    refine @SimpleGraph.Connected.mk _ K ?_ ⟨(a₀,b₀)⟩
    rintro ⟨a,b⟩ ⟨a',b'⟩
    obtain ⟨w⟩ := hG a a'
    obtain ⟨v⟩ := hH b b'
    let left : K.Walk (a,b) (a',b) := w.map (homLeft b)
    let right : K.Walk (a',b) (a',b') := v.map (homRight a')
    exact ⟨left.append right⟩
  have hmix : MixedSquares R B' K := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ ⟨hac,hbd⟩ ⟨hce,hdf⟩
    change b = d at hbd
    change c = e at hce
    subst d
    subst e
    have hb : b ≠ f := hdf.ne
    have ha : a ≠ c := hac.ne
    refine ⟨(a,f),⟨rfl,hdf⟩,⟨hac,rfl⟩,
      (fun eq => ha (congrArg Prod.fst eq)),
      (fun eq => hb (congrArg Prod.snd eq)),?_ ,?_⟩
    · rintro (⟨_,he⟩ | ⟨he,_⟩)
      · exact hb he
      · exact ha he
    · rintro (⟨_,he⟩ | ⟨he,_⟩)
      · exact hb he
      · exact ha he.symm
  obtain ⟨P',Q',hsplit,hdis,hQconst,hPconst,_⟩ :=
    local_mixed_squares_force_join R B' K hc hcover hmix n hn T hT hs
      (fun u v h => (hadj u v h).trans (hProd u v).symm) hclosed
  let P (a : A) := P' (a,b₀)
  let Q (b : B) := Q' (a₀,b)
  have hPQ (a : A) (b : B) : Disjoint (P a) (Q b) ∧ T (a,b) = P a ∪ Q b := by
    refine ⟨hdis (a,b₀) (a₀,b),?_⟩
    change T (a,b) = P' (a,b₀) ∪ Q' (a₀,b)
    rw [eq_on_connected H hH (fun b => P' (a,b))
      (fun ⦃u v⦄ h => hPconst (u:=(a,u)) (v:=(a,v)) ⟨rfl,h⟩) b₀ b,
      eq_on_connected G hG (fun a => Q' (a,b))
      (fun ⦃u v⦄ h => hQconst (u:=(u,b)) (v:=(v,b)) ⟨h,rfl⟩) a₀ a]
    exact hsplit (a,b)
  have noCommon (x : X) (h : ∀ u, x ∈ T u) : False := by
    obtain ⟨v,hne,hsub⟩ := hclosed (a₀,b₀) x (h _)
    have hl : T (a₀,b₀) ⊆ T v := by
      intro y hy
      by_cases e : y = x
      · simpa only [e] using h v
      · exact hsub (Finset.mem_erase.mpr ⟨e,hy⟩)
    exact hne (hT (Finset.eq_of_subset_of_card_le hl (by rw [hs,hs])))
  have subLeft (L₁ L₂ : A → Finset X) (R₁ R₂ : B → Finset X)
      (h₁ : ∀ a b, T (a,b) = L₁ a ∪ R₁ b)
      (h₂ : ∀ a b, T (a,b) = L₂ a ∪ R₂ b) (a : A) : L₁ a ⊆ L₂ a := by
    intro x hx
    by_contra hh
    apply noCommon x
    rintro ⟨u,v⟩
    have h : x ∈ T (a,v) := by rw [h₁]; exact Finset.mem_union.mpr (Or.inl hx)
    rw [h₂] at h ⊢
    exact Finset.mem_union.mpr (Or.inr ((Finset.mem_union.mp h).resolve_left hh))
  have subRight (L₁ L₂ : A → Finset X) (R₁ R₂ : B → Finset X)
      (h₁ : ∀ a b, T (a,b) = L₁ a ∪ R₁ b)
      (h₂ : ∀ a b, T (a,b) = L₂ a ∪ R₂ b) (b : B) : R₁ b ⊆ R₂ b := by
    intro x hx
    by_contra hh
    apply noCommon x
    rintro ⟨u,v⟩
    have h : x ∈ T (u,b) := by rw [h₁]; exact Finset.mem_union.mpr (Or.inr hx)
    rw [h₂] at h ⊢
    exact Finset.mem_union.mpr (Or.inl ((Finset.mem_union.mp h).resolve_right hh))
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
  · rintro ⟨R',S'⟩ ⟨_,_,hRS⟩
    have inc₁ : ∀ a b, T (a,b) = P a ∪ Q b := fun a b => (hPQ a b).2
    have inc₂ : ∀ a b, T (a,b) = R' a ∪ S' b := fun a b => (hRS a b).2
    exact Prod.ext (funext fun a => Finset.Subset.antisymm
      (subLeft R' P S' Q inc₂ inc₁ a) (subLeft P R' Q S' inc₁ inc₂ a))
      (funext fun b => Finset.Subset.antisymm
        (subRight R' P S' Q inc₂ inc₁ b) (subRight P R' Q S' inc₁ inc₂ b))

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
