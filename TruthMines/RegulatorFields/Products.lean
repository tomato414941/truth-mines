module

public import TruthMines.RegulatorFields.Presentation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exact determinant products

The product attached to an integral vector of exponents realizes the
parameter at the corresponding lattice point. Such a product can be
algebraic only at weight zero, in which case its value is exactly one.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence FieldDerivation PadicLogarithms IntermediateField
open scoped Classical

variable {A : Type}

namespace Parameters

variable {k K V : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W)

lemma sum (s : Finset A) {v : A → V} (hv : ∀ i ∈ s, v i ∈ Λ) :
    C.η (∑ i ∈ s, v i) = ∏ i ∈ s, C.η (v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, C.zero]
  | @insert a s ha ih =>
    have hs (i) (hi : i ∈ s) := hv i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      C.add _ (hv a (Finset.mem_insert_self _ _)) _ (Λ.sum_mem hs), ih hs]

lemma algebraic_iff {v : V} (hv : v ∈ Λ) : IsAlgebraic k (C.η v) ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, C.zero]; exact isAlgebraic_one⟩
  by_contra hn
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  obtain ⟨D,hD,-⟩ := C.vary ((Algebra.linearMap ℚ K).comp t) 0
  have he := deriv_zero_of_isAlgebraic D h
  rw [hD _ hv, LinearMap.comp_apply, ht, Algebra.linearMap_apply, map_one, mul_one] at he
  exact C.ne v hv he

end Parameters

namespace System

variable {p : ℕ} [Fact p.Prime] [Fintype A] {d : A → System p}
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E]
  {hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E}

lemma Presents.product {C : Parameters (cpAlg p) (lattice d hE) (space d)}
    (hC : Presents d hE C) (m : A → ℤ) :
    C.η (∑ a, m a • primeTrace (hE a)) = ∏ a, ((d a).data.common (hE a)).det ^ m a := by
  have hm (a) : primeTrace (hE a) ∈ lattice d hE := Submodule.subset_span (Set.mem_range_self a)
  rw [C.sum _ (v := fun a => m a • primeTrace (hE a)) (fun a _ => Submodule.smul_mem _ _ (hm a))]
  exact Finset.prod_congr rfl fun a _ => by rw [C.zsmul (hm a), hC.determinant]

theorem determinant_relations [Normal ℚ E] (d : A → System p)
    (hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E) (m : A → ℤ) :
    let P := ∏ a, ((d a).data.common (hE a)).det ^ m a
    (IsAlgebraic (cpAlg p) P ↔ ∑ a, m a • primeTrace (hE a) = 0) ∧
    (IsAlgebraic (cpAlg p) P → P = 1) := by
  obtain ⟨C,hC⟩ := presentation d hE
  have hm (a) : primeTrace (hE a) ∈ lattice d hE := Submodule.subset_span (Set.mem_range_self a)
  have he : ∑ a, m a • primeTrace (hE a) ∈ lattice d hE :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hm a)
  dsimp only
  rw [← hC.product m, C.algebraic_iff he]
  exact ⟨Iff.rfl,fun h => by rw [h,C.zero]⟩

end System
end TruthMines.RegulatorFields
