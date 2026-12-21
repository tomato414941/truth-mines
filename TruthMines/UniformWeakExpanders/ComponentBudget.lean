module

public import TruthMines.UniformWeakExpanders.WeakExpansionTarget
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open SimpleGraph Finset
open scoped BigOperators

namespace TruthMines.UniformWeakExpanders

private def cutIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) : Finset G.Dart :=
  Finset.univ.filter fun a => a.snd ∈ s ∧ a.fst ∉ s

private theorem cutIn_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) :
    (cutIn G s).card =
      (Finset.univ.filter fun a : G.Dart => a.fst ∈ s ∧ a.snd ∉ s).card := by
  let e : G.Dart ≃ G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  apply Finset.card_bijective e e.bijective
  intro a
  simp only [cutIn, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Disjoint half-sized shores whose outer neighbors lie in X can be
charged to the total degree of X. Useful for deleted-graph components. -/
theorem disjoint_small_shore_cut_budget {V I : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset I)
    (S : I → Finset V) (X : Finset V) (Δ : ℕ) (α : ℚ)
    (hexp : EdgeExpansion G α)
    (hs : ∀ i ∈ J, 2 * (S i).card ≤ Fintype.card V)
    (hd : (J : Set I).PairwiseDisjoint S)
    (hX : ∀ i ∈ J, ∀ a b, a ∈ S i → b ∉ S i → G.Adj a b → b ∈ X)
    (hdeg : ∀ v ∈ X, G.degree v ≤ Δ) :
    α * ((∑ i ∈ J, (S i).card : ℕ) : ℚ) ≤ ((Δ * X.card : ℕ) : ℚ) := by
  classical
  let Darts : I → Finset G.Dart := fun i => cutIn G (S i)
  have hdisj : (J : Set I).PairwiseDisjoint Darts := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hs1 : a.snd ∈ S i := (Finset.mem_filter.mp ha).2.1
    have hs2 : a.snd ∈ S j := (Finset.mem_filter.mp hb).2.1
    exact (Finset.disjoint_left.mp (hd hi hj hij) hs1 hs2)
  have hsub : J.biUnion Darts ⊆ (Finset.univ.filter fun a : G.Dart => a.fst ∈ X) := by
    intro a ha
    obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp ha
    have hinfo := (mem_filter.mp hmem).2
    exact mem_filter.mpr ⟨mem_univ _, hX i hi _ _ hinfo.1 hinfo.2 a.adj.symm⟩
  have hb : (∑ i ∈ J, (Darts i).card) ≤ Δ * X.card := by
    rw [← Finset.card_biUnion hdisj]
    refine (card_le_card hsub).trans ?_
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ X (fun a : G.Dart => a.fst)]
    simp only [G.dart_fst_fiber_card_eq_degree]
    calc
      (∑ v ∈ X, G.degree v) ≤ ∑ _v ∈ X, Δ := Finset.sum_le_sum hdeg
      _ = Δ * X.card := by simp [Nat.mul_comm]
  calc
    α * ((∑ i ∈ J, (S i).card : ℕ) : ℚ) =
        ∑ i ∈ J, α * ((S i).card : ℚ) := by push_cast; rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ J, ((Darts i).card : ℚ) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [Darts, cutIn_card] using hexp (S i) (hs i hi)
    _ ≤ ((Δ * X.card : ℕ) : ℚ) := by exact_mod_cast hb



/-- Project a connected component after deleting vertices back to
the original vertex type. -/
noncomputable def componentShore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Finset V) (Q : (G.induce {v : V | v ∉ X}).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ h : v ∉ X, (G.induce {v : V | v ∉ X}).connectedComponentMk ⟨v,h⟩ = Q

@[simp]
theorem mem_componentShore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Finset V) (Q : (G.induce {v : V | v ∉ X}).ConnectedComponent) (v : V) :
    v ∈ componentShore G X Q ↔
      ∃ h : v ∉ X, (G.induce {x : V | x ∉ X}).connectedComponentMk ⟨v,h⟩ = Q := by
  classical
  simp only [componentShore, Finset.mem_filter, Finset.mem_univ, true_and]

/-- All components at most half the original order are collectively
bounded by the degree budget of the deleted vertices. -/
theorem small_components_after_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (J : Finset (G.induce {v : V | v ∉ X}).ConnectedComponent)
    (Δ : ℕ) (α : ℚ)
    (hexp : EdgeExpansion G α)
    (hs : ∀ i ∈ J, 2 * (componentShore G X i).card ≤ Fintype.card V)
    (hdeg : ∀ v ∈ X, G.degree v ≤ Δ) :
    α * ((∑ i ∈ J, (componentShore G X i).card : ℕ) : ℚ) ≤ ((Δ * X.card : ℕ) : ℚ) := by
  classical
  have hd : (J : Set _).PairwiseDisjoint (componentShore G X) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨h1,h2⟩ := (mem_componentShore G X i a).mp ha
    obtain ⟨h3,h4⟩ := (mem_componentShore G X j a).mp hb
    exact hij (h2.symm.trans h4)
  have hX : ∀ i ∈ J, ∀ a b, a ∈ componentShore G X i →
      b ∉ componentShore G X i → G.Adj a b → b ∈ X := by
    intro i hi a b ha hb hab
    by_contra hbn
    obtain ⟨han,hcomp⟩ := (mem_componentShore G X i a).mp ha
    have hgeo : (G.induce {v : V | v ∉ X}).Adj ⟨a,han⟩ ⟨b,hbn⟩ := hab
    have eq := ConnectedComponent.connectedComponentMk_eq_of_adj hgeo
    apply hb
    exact (mem_componentShore G X i b).mpr ⟨hbn, eq.symm.trans hcomp⟩
  exact disjoint_small_shore_cut_budget G J (componentShore G X) X Δ α hexp hs hd hX hdeg



/-- Sufficient remaining mass yields a component larger than half
the original graph, not merely half the remaining graph. -/
theorem exists_large_component_after_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (Δ : ℕ) (α : ℚ)
    (hexp : EdgeExpansion G α)
    (hdeg : ∀ v ∈ X, G.degree v ≤ Δ)
    (hmass : ((Δ * X.card : ℕ) : ℚ) <
      α * (((Finset.univ \ X).card : ℕ) : ℚ)) :
    ∃ i : (G.induce {v : V | v ∉ X}).ConnectedComponent,
      Fintype.card V < 2 * (componentShore G X i).card := by
  classical
  let H := G.induce {v : V | v ∉ X}
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let J : Finset H.ConnectedComponent := Finset.univ
  have hd : (J : Set _).PairwiseDisjoint (componentShore G X) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨h1,h2⟩ := (mem_componentShore G X i a).mp ha
    obtain ⟨h3,h4⟩ := (mem_componentShore G X j a).mp hb
    exact hij (h2.symm.trans h4)
  have hcover : J.biUnion (componentShore G X) = Finset.univ \ X := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ((mem_componentShore G X i a).mp h).1
    · intro ha
      refine ⟨H.connectedComponentMk ⟨a,ha⟩, Finset.mem_univ _, ?_⟩
      exact (mem_componentShore G X _ a).mpr ⟨ha, rfl⟩
  have hsum : (∑ i ∈ J, (componentShore G X i).card) =
      (Finset.univ \ X).card := (Finset.card_biUnion hd).symm.trans (congrArg Finset.card hcover)
  by_contra hmain
  have hs : ∀ i ∈ J, 2 * (componentShore G X i).card ≤ Fintype.card V :=
    fun i _ => le_of_not_gt (fun h => hmain ⟨i,h⟩)
  have h := small_components_after_delete G X J Δ α hexp hs hdeg
  rw [hsum] at h
  exact (not_lt_of_ge h) hmass


end TruthMines.UniformWeakExpanders
