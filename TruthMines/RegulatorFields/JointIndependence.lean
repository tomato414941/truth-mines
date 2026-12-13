module

public import TruthMines.RegulatorFields.Parameters
import Mathlib.RingTheory.Localization.Module

/-!
# Algebraic independence on pairs of bases

Any independent weights and independent scalar unit entries, including
linear combinations in their respective groups, give jointly independent
parameters. Only the weights require dividing the prescribed derivatives
by the corresponding parameter.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open Core.NumberTheory.Transcendence.FieldDerivation
open scoped Classical

variable {k K V ι ι' : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W)

private lemma extend_assignment {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {x : ι → V}
    (hx : LinearIndependent K x) (y : ι → W) :
    ∃ ψ : V →ₗ[K] W, ∀ i, ψ (x i) = y i := by
  obtain ⟨ψ,hψ⟩ := ((Finsupp.linearCombination K y).comp hx.repr).exists_extend
  refine ⟨ψ, fun i => ?_⟩
  have h := LinearMap.congr_fun hψ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, hx.repr_eq_single i ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ rfl,
    Finsupp.linearCombination_single, one_smul] using h

theorem independent {v : ι → V} {x : ι' → K}
    (hv : ∀ i, v i ∈ Λ) (hx : ∀ i, x i ∈ W)
    (hi : LinearIndependent ℤ v) (hj : LinearIndependent ℚ x) :
    AlgebraicIndependent k (Sum.elim (C.η ∘ v) (C.χ ∘ x)) := by
  refine algebraicIndependent_iff_deriv.mpr fun y => ?_
  have hi' := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hi
  obtain ⟨t,ht⟩ := extend_assignment hi' (fun i => y (.inl i) / C.η (v i))
  obtain ⟨h,hh⟩ := extend_assignment hj (fun i => y (.inr i))
  obtain ⟨D,h₁,h₂⟩ := C.vary t h
  refine ⟨D, fun j => ?_⟩
  cases j with
  | inl i =>
    change D (C.η (v i)) = _
    rw [h₁ _ (hv i), ht, mul_div_cancel₀ _ (C.ne _ (hv i))]
  | inr i => exact (h₂ _ (hx i)).trans (hh i)

variable {L : Submodule ℤ V} {U : Submodule ℚ K}

/-- Multiplicative generators followed by additive ones, on arbitrary
bases of the two subgroups. -/
def generators (e : Module.Basis ι ℤ L) (b : Module.Basis ι' ℚ U) : ι ⊕ ι' → K :=
  Sum.elim (fun i => C.η (e i)) (fun j => C.χ (b j))

theorem generators_independent (hL : L ≤ Λ) (hU : U ≤ W)
    (e : Module.Basis ι ℤ L) (b : Module.Basis ι' ℚ U) :
    AlgebraicIndependent k (C.generators e b) :=
  C.independent (v := L.subtype ∘ e) (x := U.subtype ∘ b)
    (fun i => hL (e i).property) (fun i => hU (b i).property)
    (e.linearIndependent.map' L.subtype (Submodule.ker_subtype L))
    (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U))

end TruthMines.RegulatorFields.Parameters
