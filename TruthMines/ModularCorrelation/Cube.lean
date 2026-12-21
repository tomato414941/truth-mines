module

public import TruthMines.ModularCorrelation.Defs
public import Mathlib.Tactic.Linarith

/-!
# Differences of multilinear polynomials on subcubes
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {I K : Type} [DecidableEq I] [Field K] {m : ℕ}

/-- Multilinear expansion with coefficient table c, evaluated at support X. -/
def cubeEval (c : Finset I → K) (X : Finset I) : K :=
  ∑ S ∈ X.powerset, c S

def Vanishes (c : Finset I → K) (T : Finset I) (r : ZMod m) : Prop :=
  ∀ X ⊆ T, (X.card : ZMod m) = r → cubeEval c X = 0

def BoundedOn (c : Finset I → K) (T : Finset I) (a : ℕ) : Prop :=
  ∀ S ⊆ T, a < S.card → c S = 0

/-- Set W to all ones and subtract the all-zero specialization. -/
def groupDiff (c : Finset I → K) (W S : Finset I) : K :=
  ∑ U ∈ W.powerset.erase ∅, c (S ∪ U)

variable (c : Finset I → K) {T W X : Finset I}

lemma sum_split (h : Disjoint X W) :
    cubeEval c (X ∪ W) = ∑ S ∈ X.powerset, ∑ U ∈ W.powerset, c (S ∪ U) := by
  unfold cubeEval
  rw [← sum_product (f := fun p : Finset I × Finset I => c (p.1 ∪ p.2))]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ X,S ∩ W))
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    simp only [mem_product,mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro S _
    simp only [mem_product,mem_powerset]
    exact ⟨inter_subset_right,inter_subset_right⟩
  · rintro ⟨S,U⟩ hp
    simp only [mem_product,mem_powerset] at hp
    simp only [disjoint_left] at h
    apply Prod.ext <;> ext i <;> simp only [mem_inter,mem_union] <;> grind
  · intro S hS
    have hs := mem_powerset.mp hS
    ext i
    simp only [mem_union,mem_inter]
    grind

lemma groupDiff_eval (h : Disjoint X W) :
    cubeEval (groupDiff c W) X = cubeEval c (X ∪ W) - cubeEval c X := by
  rw [sum_split c h, cubeEval, cubeEval, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [eq_sub_iff_add_eq]
  simp [groupDiff]

lemma insert_eval {i : I} (hi : i ∉ X) :
    cubeEval c (insert i X) = cubeEval c X + ∑ S ∈ X.powerset, c (insert i S) := by
  have h : Disjoint X ({i} : Finset I) := by simpa
  have hs : ({i} : Finset I).powerset = {∅,{i}} := by
    rw [← insert_empty_eq i, powerset_insert]
    simp
  have ht := sum_split c h
  rw [hs] at ht
  simpa [sum_add_distrib,cubeEval] using ht

lemma diff_subset {S U : Finset I} (hW : W ⊆ T)
    (hS : S ⊆ T \ W) (hU : U ⊆ W) :
    S ∪ U ⊆ T ∧ Disjoint S U := by
  refine ⟨union_subset (hS.trans sdiff_subset) (hU.trans hW),disjoint_left.mpr ?_⟩
  intro i hi hu
  exact (mem_sdiff.mp (hS hi)).2 (hU hu)

variable {c} {a : ℕ} {r : ZMod m}

lemma Vanishes.diff (hc : Vanishes c T r) (hW : W ⊆ T) (hw : W.card = m) :
    Vanishes (groupDiff c W) (T \ W) r := by
  intro S hS hs
  obtain ⟨hsub,hdis⟩ := diff_subset hW hS (Subset.refl W)
  rw [groupDiff_eval c hdis,hc _ hsub, hc _ (hS.trans sdiff_subset) hs, sub_self]
  rw [card_union_of_disjoint hdis,hw,Nat.cast_add,ZMod.natCast_self,add_zero,hs]

lemma BoundedOn.diff (hc : BoundedOn c T (a+1)) (hW : W ⊆ T) :
    BoundedOn (groupDiff c W) (T \ W) a := by
  intro S hS hs
  apply sum_eq_zero
  intro U hU
  obtain ⟨hn,hp⟩ := mem_erase.mp hU
  obtain ⟨hu,hd⟩ := diff_subset hW hS (mem_powerset.mp hp)
  apply hc _ hu
  rw [card_union_of_disjoint hd]
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  omega

lemma BoundedOn.top_diff (hc : BoundedOn c T (a+1)) (hW : W ⊆ T)
    {S : Finset I} (hS : S ⊆ T \ W) (hs : S.card = a) :
    groupDiff c W S = ∑ i ∈ W, c (insert i S) := by
  have he : W.powersetCard 1 ⊆ W.powerset.erase ∅ := by
    intro U hU
    obtain ⟨hu,hw⟩ := mem_powersetCard.mp hU
    exact mem_erase.mpr ⟨by rintro rfl; simp at hw,mem_powerset.mpr hu⟩
  unfold groupDiff
  rw [← sum_subset he, powersetCard_one, sum_map]
  · simp
  intro U hU hu
  obtain ⟨hn,hp⟩ := mem_erase.mp hU
  have hsub := mem_powerset.mp hp
  have hne : U.card ≠ 1 := fun h => hu (mem_powersetCard.mpr ⟨hsub,h⟩)
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨huw,hd⟩ := diff_subset hW hS hsub
  apply hc _ huw
  rw [card_union_of_disjoint hd]
  omega

end TruthMines.ModularCorrelation
