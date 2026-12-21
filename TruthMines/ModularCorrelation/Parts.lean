module

public import TruthMines.ModularCorrelation.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lifting local linear combinations to products on any subset
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {J X Y T K : Type} [Field K]

/-- Linear combinations with restricted support. -/
def parts (v : T → X → K) (p : T → Prop) : Submodule K (X → K) :=
  Submodule.span K (Set.range fun t : {t // p t} => v t.val)

lemma part_mem {v : T → X → K} {p : T → Prop} {t : T} (ht : p t) :
    v t ∈ parts v p := Submodule.subset_span ⟨⟨t,ht⟩,rfl⟩

lemma parts_all {v : T → X → K} (hv : ∀ f, f ∈ Submodule.span K (Set.range v))
    {p : T → Prop} (hp : ∀ t, p t) (f : X → K) : f ∈ parts v p := by
  have h : Set.range v ⊆ Set.range (fun t : {t // p t} => v t.val) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨t,hp t⟩,rfl⟩
  exact Submodule.span_mono h (hv f)

/-- Product closure is used both to expand a monomial term in the
agreement identity and to span all point indicators. -/
lemma parts_product [Fintype J] [Fintype T] {v : T → X → K}
    {p : J → T → Prop} {f : J → X → K} (x : Y → J → X)
    (W : Submodule K (Y → K)) (hf : ∀ i, f i ∈ parts v (p i))
    (hw : ∀ a : J → T, (∀ i, p i (a i)) →
      (fun y => ∏ i, v (a i) (x y i)) ∈ W) :
    (fun y => ∏ i, f i (x y i)) ∈ W := by
  classical
  have h (i : J) : ∃ c : {t // p i t} → K,
      ∑ t : {t // p i t}, c t • v t.val = f i :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hf i)
  choose c hc using h
  let I := (i : J) → {t // p i t}
  have he : (fun y => ∏ i, f i (x y i)) =
      ∑ a : I, (∏ i, c i (a i)) • (fun y => ∏ i, v (a i).val (x y i)) := by
    funext y
    have h1 (i : J) : f i (x y i) = ∑ t : {t // p i t}, c i t * v t.val (x y i) := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun (hc i) (x y i)).symm
    simp only [h1, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    rfl
  rw [he]
  exact W.sum_mem fun a _ => W.smul_mem _ (hw (fun i => (a i).val) fun i => (a i).property)

/-- The count bound holds over any finite field. -/
lemma card_of_parts [Fintype X] [Fintype T] [Fintype K] (v : T → X → K)
    (h : ∀ f, f ∈ Submodule.span K (Set.range v)) : Fintype.card X ≤ Fintype.card T := by
  classical
  let ev (c : T → K) := ∑ t, c t • v t
  have he : Function.Surjective ev := fun f =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (h f)
  have hc := Fintype.card_le_of_surjective ev he
  rw [Fintype.card_fun,Fintype.card_fun] at hc
  by_contra! hlt
  exact (not_lt.mpr hc) (Nat.pow_lt_pow_right Fintype.one_lt_card hlt)

end TruthMines.ModularCorrelation
