/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenLaw
import Mathlib.Tactic

/-! Exact geometric symmetries and the two boundary-spin features of the
two-sided chain. The statements refer to the actual finite moments of the
independent-increment probability, not a separately posited kernel. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem mem_edgeInterval (a t i : ℤ) :
    i∈edgeInterval a t ↔ (a ≤ i ∧ i<t) ∨ (t ≤ i ∧ i<a) := by
  unfold edgeInterval
  rw [Finset.mem_Ico]
  omega

theorem mem_oddEdges (a i : ℤ) (T : Finset ℤ) :
    i∈oddEdges a T ↔ Odd (edgeCount a T i) := by
  simp only [oddEdges,mem_filter]
  refine ⟨And.right, fun h=>⟨?_,h⟩⟩
  rcases h with ⟨p,hp⟩
  unfold edgeCount at hp
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0<(T.filter (fun t=>i∈edgeInterval a t)).card)
  exact mem_biUnion.mpr ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩

theorem edgeCount_image (a b : ℤ) (T : Finset ℤ) (f g : ℤ ≃ ℤ) (i : ℤ)
    (h : ∀ t,i∈edgeInterval a t ↔ g i∈edgeInterval b (f t)) :
    edgeCount b (T.image f) (g i)=edgeCount a T i := by
  classical
  unfold edgeCount
  have hEq : (T.image f).filter (fun t=>g i ∈edgeInterval b t)=
      (T.filter (fun t=>i∈edgeInterval a t)).image f := by
    ext j
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,he⟩
      exact ⟨t,⟨ht,(h t).mpr he⟩,rfl⟩
    · rintro ⟨t,⟨ht,he⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,(h t).mp he⟩
  rw [hEq,card_image_of_injective _ f.injective]

theorem oddEdges_image (a b : ℤ) (T : Finset ℤ) (f g : ℤ ≃ ℤ)
    (h : ∀ t i,i∈edgeInterval a t ↔ g i∈edgeInterval b (f t)) :
    oddEdges b (T.image f)=(oddEdges a T).image g := by
  classical
  ext i
  obtain ⟨j,rfl⟩ := g.surjective i
  rw [mem_oddEdges,edgeCount_image a b T f g j (fun t=>h t j)]
  simp [mem_image,g.injective.eq_iff,mem_oddEdges]

def timeReverse (k : ℤ) : ℤ ≃ ℤ where
  toFun t := 2*k-1-t
  invFun t := 2*k-1-t
  left_inv := by intro t; dsimp; omega
  right_inv := by intro t; dsimp; omega

def edgeReverse (k : ℤ) : ℤ ≃ ℤ where
  toFun t := 2*k-2-t
  invFun t := 2*k-2-t
  left_inv := by intro t; dsimp; omega
  right_inv := by intro t; dsimp; omega

theorem oddEdges_translate (a d : ℤ) (T : Finset ℤ) :
    oddEdges (a+d) (T.image (fun t=>t+d))=
      (oddEdges a T).image (fun i=>i+d) := by
  apply oddEdges_image a (a+d) T (Equiv.addRight d) (Equiv.addRight d)
  intro t i
  change i∈edgeInterval a t ↔ i+d∈edgeInterval (a+d) (t+d)
  simp only [mem_edgeInterval]
  omega

theorem oddEdges_reverse (a k : ℤ) (T : Finset ℤ) :
    oddEdges (timeReverse k a) (T.image (timeReverse k))=
      (oddEdges a T).image (edgeReverse k) := by
  apply oddEdges_image a _ T (timeReverse k) (edgeReverse k)
  intro t i
  simp only [mem_edgeInterval,timeReverse,edgeReverse,Equiv.coe_fn_mk]
  omega

def monomialMean (ρ : ℝ) (T : Finset ℤ) : ℝ :=
  if Even T.card then ρ^(oddEdges 0 T).card else 0

theorem monomialMean_at (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (T : Finset ℤ) (a : ℤ) :
    monomialMean ρ T=if Even T.card then ρ^(oddEdges a T).card else 0 := by
  unfold monomialMean
  rw [← chainMoment ρ hρ0 hρ1 0 T,chainMoment ρ hρ0 hρ1 a T]

theorem monomialMean_translate (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (T : Finset ℤ) (d : ℤ) :
    monomialMean ρ (T.image (fun t=>t+d))=monomialMean ρ T := by
  rw [monomialMean_at ρ hρ0 hρ1 _ (0+d),oddEdges_translate 0 d,
    card_image_of_injective _ (fun a b h=>by omega),
    card_image_of_injective _ (fun a b h=>by omega)]
  rfl

theorem monomialMean_reverse (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (T : Finset ℤ) (k : ℤ) :
    monomialMean ρ (T.image (timeReverse k))=monomialMean ρ T := by
  rw [monomialMean_at ρ hρ0 hρ1 _ (timeReverse k 0),oddEdges_reverse 0 k,
    card_image_of_injective _ (edgeReverse k).injective,
    card_image_of_injective _ (timeReverse k).injective]
  rfl

theorem edgeCount_union (a i : ℤ) {T U : Finset ℤ} (h : Disjoint T U) :
    edgeCount a (T∪U) i=edgeCount a T i+edgeCount a U i := by
  unfold edgeCount
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

theorem edgeCount_zero {a i : ℤ} {T : Finset ℤ}
    (h : ∀ t∈T,i∉edgeInterval a t) : edgeCount a T i=0 := by
  unfold edgeCount
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr h

theorem edgeCount_full {a i : ℤ} {T : Finset ℤ}
    (h : ∀ t∈T,i∈edgeInterval a t) : edgeCount a T i=T.card := by
  unfold edgeCount
  rw [filter_eq_self.mpr h]

theorem oddEdges_positive {k : ℤ} {T : Finset ℤ} (hT : ∀ t∈T,k≤t)
    {i : ℤ} (hi : i∈oddEdges k T) : k ≤ i := by
  by_contra hn
  have h := edgeCount_zero (a:=k) (i:=i) (T:=T) (fun t ht he => by
    have := hT t ht; rw [mem_edgeInterval] at he; omega)
  rw [mem_oddEdges,h] at hi
  simp at hi

theorem oddEdges_negative {k : ℤ} {T : Finset ℤ} (hT : ∀ t∈T,t≤k)
    {i : ℤ} (hi : i∈oddEdges k T) : i<k := by
  by_contra hn
  have h := edgeCount_zero (a:=k) (i:=i) (T:=T) (fun t ht he => by
    have := hT t ht; rw [mem_edgeInterval] at he; omega)
  rw [mem_oddEdges,h] at hi
  simp at hi

theorem negative_reroot_count {k : ℤ} {T : Finset ℤ} (hT : ∀ t∈T,t<k) (i : ℤ)
    (hi : i≠k-1) : edgeCount k T i=edgeCount (k-1) T i := by
  unfold edgeCount
  congr 1
  ext t
  simp only [mem_filter,mem_edgeInterval]
  constructor <;> intro h
  · exact ⟨h.1,by have := hT t h.1; omega⟩
  · exact ⟨h.1,by have := hT t h.1; omega⟩

theorem negative_reroot_oddEdges {k : ℤ} {T : Finset ℤ}
    (hT : ∀ t∈T,t<k) :
    oddEdges k T=if Odd T.card then insert (k-1) (oddEdges (k-1) T)
      else oddEdges (k-1) T := by
  classical
  have hb : k-1∉oddEdges (k-1) T := fun h =>
    (lt_irrefl _ (oddEdges_negative (fun t ht=>by have :=hT t ht; omega) h))
  have hc : edgeCount k T (k-1)=T.card := edgeCount_full (fun t ht=>by
    have :=hT t ht; rw [mem_edgeInterval]; omega)
  ext i
  by_cases hi : i=k-1
  · subst i
    rw [mem_oddEdges,hc]
    by_cases ho : Odd T.card <;> simp [ho,hb]
  · rw [mem_oddEdges,negative_reroot_count hT i hi]
    by_cases ho : Odd T.card <;> simp [ho,hi,mem_oddEdges]

theorem oddEdges_split {k : ℤ} {T U : Finset ℤ}
    (hT : ∀ t∈T,t<k) (hU : ∀ u∈U,k≤u) :
    oddEdges k (T∪U)=oddEdges k T∪oddEdges k U := by
  classical
  have hdisj : Disjoint T U := Finset.disjoint_left.mpr (fun t ht hu=>by
    have := hT t ht; have := hU t hu; omega)
  ext i
  rw [mem_oddEdges,mem_union,mem_oddEdges,mem_oddEdges,edgeCount_union k i hdisj]
  by_cases hi : i<k
  · have h := edgeCount_zero (a:=k) (i:=i) (T:=U) (fun t ht he=>by
      have :=hU t ht; rw [mem_edgeInterval] at he; omega)
    simp [h]
  · have h := edgeCount_zero (a:=k) (i:=i) (T:=T) (fun t ht he=>by
      have :=hT t ht; rw [mem_edgeInterval] at he; omega)
    simp [h]

theorem oddEdges_split_card {k : ℤ} {T U : Finset ℤ}
    (hT : ∀ t∈T,t<k) (hU : ∀ u∈U,k≤u) :
    (oddEdges k (T∪U)).card=(oddEdges k T).card+(oddEdges k U).card := by
  rw [oddEdges_split hT hU,card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun i hi hu=>by
    have h1:=oddEdges_negative (fun t ht=>(hT t ht).le) hi
    have h2:=oddEdges_positive hU hu
    omega)

def boundaryEvenFeature (ρ : ℝ) (k : ℤ) (T : Finset ℤ) : ℝ :=
  if Even T.card then ρ^(oddEdges k T).card else 0

def boundaryOddFeature (ρ : ℝ) (k : ℤ) (T : Finset ℤ) : ℝ :=
  if Odd T.card then Real.sqrt ρ*ρ^(oddEdges k T).card else 0

/-- The reflected moment kernel has exactly the two real boundary-spin
features. In particular its every finite matrix is positive semidefinite. -/
theorem chain_reflection_features (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (k : ℤ) (T U : Finset ℤ) (hT : ∀ t∈T,k≤t) (hU : ∀ u∈U,k≤u) :
    monomialMean ρ ((T.image (timeReverse k))∪U)=
      boundaryEvenFeature ρ k T*boundaryEvenFeature ρ k U+
      boundaryOddFeature ρ k T*boundaryOddFeature ρ k U := by
  classical
  let V := T.image (timeReverse k)
  have hV : ∀ t∈V,t<k := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have :=hT s hs
    change 2*k-1-s<k
    omega
  have hcard : V.card=T.card := card_image_of_injective _ (timeReverse k).injective
  have hodd : (oddEdges (k-1) V).card=(oddEdges k T).card := by
    have h := oddEdges_reverse k k T
    change oddEdges (2*k-1-k) V = _ at h
    rw [show 2*k-1-k=k-1 by omega] at h
    rw [h,card_image_of_injective _ (edgeReverse k).injective]
  have hVdisj : Disjoint V U := Finset.disjoint_left.mpr fun t ht hu=>by
    have :=hV t ht; have :=hU t hu; omega
  have hn : k-1 ∉ oddEdges (k-1) V := fun h =>
    (lt_irrefl _ (oddEdges_negative (fun t ht=>by have :=hV t ht; omega) h))
  change monomialMean ρ (V∪U)=_
  rw [monomialMean_at ρ hρ0 hρ1 _ k,card_union_of_disjoint hVdisj,
    oddEdges_split_card hV hU,negative_reroot_oddEdges hV,hcard]
  unfold boundaryEvenFeature boundaryOddFeature
  rcases Nat.even_or_odd T.card with hTE | hTO <;>
    rcases Nat.even_or_odd U.card with hUE | hUO
  · have h := hTE.add hUE
    simp [h,hTE,hUE,Nat.not_odd_iff_even.mpr hTE,Nat.not_odd_iff_even.mpr hUE,hodd,pow_add]
  · have h := hTE.add_odd hUO
    simp [Nat.not_even_iff_odd.mpr h,hTE,hUO,Nat.not_odd_iff_even.mpr hTE,
      Nat.not_even_iff_odd.mpr hUO]
  · have h := hTO.add_even hUE
    simp [Nat.not_even_iff_odd.mpr h,hTO,hUE,Nat.not_even_iff_odd.mpr hTO,
      Nat.not_odd_iff_even.mpr hUE]
  · have h := hTO.add_odd hUO
    simp [h,hTO,hUO,Nat.not_even_iff_odd.mpr hTO,Nat.not_even_iff_odd.mpr hUO,
      card_insert_of_notMem hn,hodd,pow_add,Real.mul_self_sqrt hρ0]
    ring_nf
    rw [Real.sq_sqrt hρ0]
    ring

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
