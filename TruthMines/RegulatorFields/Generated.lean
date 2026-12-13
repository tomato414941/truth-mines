module

public import TruthMines.RegulatorFields.JointIndependence
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Core
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rational fields in a simultaneous parametrization

A pair consisting of a subgroup of weights and a subspace of scalar
entries determines a field. Bases give a rational parametrization and
the sum of the two ranks is its transcendence degree.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField Cardinal

variable {k K V ι ι' : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W)

lemma zero : C.η 0 = 1 := by
  apply mul_left_cancel₀ (C.ne 0 Λ.zero_mem)
  rw [← C.add _ Λ.zero_mem _ Λ.zero_mem, add_zero, mul_one]

lemma neg {v : V} (hv : v ∈ Λ) : C.η (-v) = (C.η v)⁻¹ := by
  apply mul_left_cancel₀ (C.ne v hv)
  rw [← C.add _ hv _ (Λ.neg_mem hv), add_neg_cancel, C.zero, mul_inv_cancel₀ (C.ne v hv)]

lemma zsmul {v : V} (hv : v ∈ Λ) (m : ℤ) : C.η (m • v) = C.η v ^ m := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul, zpow_zero, C.zero]
  | succ n ih =>
    rw [add_smul, one_smul, C.add _ (Λ.smul_mem _ hv) _ hv, ih, zpow_add₀ (C.ne _ hv), zpow_one]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, C.add _ (Λ.smul_mem _ hv) _ (Λ.neg_mem hv),
      C.neg hv, ih, zpow_sub₀ (C.ne _ hv), zpow_one, div_eq_mul_inv]

def field (L : Submodule ℤ V) (U : Submodule ℚ K) : IntermediateField k K :=
  adjoin k (C.η '' (L : Set V) ∪ C.χ '' (U : Set K))

lemma field_le_iff (L : Submodule ℤ V) (U : Submodule ℚ K) (B : IntermediateField k K) :
    C.field L U ≤ B ↔ (∀ v ∈ L, C.η v ∈ B) ∧ ∀ x ∈ U, C.χ x ∈ B := by
  rw [field, adjoin_le_iff, Set.union_subset_iff, Set.image_subset_iff, Set.image_subset_iff]
  rfl

lemma eta_span {s : Set V} (hs : Submodule.span ℤ s ≤ Λ) (B : IntermediateField k K) :
    (∀ v ∈ Submodule.span ℤ s, C.η v ∈ B) ↔ ∀ v ∈ s, C.η v ∈ B := by
  refine ⟨fun h v hv => h v (Submodule.subset_span hv), fun h v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => rw [C.zero]; exact B.one_mem
  | add v w hv hw ih jh => rw [C.add _ (hs hv) _ (hs hw)]; exact B.mul_mem ih jh
  | smul a v hv ih => rw [C.zsmul (hs hv)]; exact zpow_mem ih a

lemma chi_span (s : Set K) (B : IntermediateField k K) :
    (∀ x ∈ Submodule.span ℚ s, C.χ x ∈ B) ↔ ∀ x ∈ s, C.χ x ∈ B := by
  refine ⟨fun h x hx => h x (Submodule.subset_span hx), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact B.zero_mem
  | add x y _ _ ih jh => rw [map_add]; exact B.add_mem ih jh
  | smul a x _ ih =>
    rw [map_smul, Rat.smul_def]
    exact B.mul_mem (SubfieldClass.ratCast_mem _ _) ih

variable {L : Submodule ℤ V} {U : Submodule ℚ K}

lemma span_basis {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {N : Submodule R M} (e : Module.Basis ι R N) :
    Submodule.span R (Set.range (N.subtype ∘ e)) = N := by
  rw [Set.range_comp, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem generated (hL : L ≤ Λ) (e : Module.Basis ι ℤ L) (b : Module.Basis ι' ℚ U) :
    C.field L U = adjoin k (Set.range (C.generators e b)) := by
  refine eq_of_forall_ge_iff fun B => ?_
  have h := C.eta_span ((span_basis e).le.trans hL) B
  have g := C.chi_span (Set.range (U.subtype ∘ b)) B
  rw [span_basis e] at h
  rw [span_basis b] at g
  rw [field_le_iff, h, g, adjoin_le_iff, Set.range_subset_iff]
  refine ⟨fun ⟨h₁,h₂⟩ j => ?_, fun h => ?_⟩
  · cases j with
    | inl i => exact h₁ _ (Set.mem_range_self i)
    | inr i => exact h₂ _ (Set.mem_range_self i)
  · constructor
    · rintro _ ⟨i,rfl⟩
      exact h (.inl i)
    · rintro _ ⟨i,rfl⟩
      exact h (.inr i)

theorem trdeg [Module.Finite ℤ L] (hL : L ≤ Λ) (hU : U ≤ W) :
    Algebra.trdeg k (C.field L U) = Module.rank ℤ L + Module.rank ℚ U := by
  have : Module.IsTorsionFree ℤ V := .trans ℚ
  let e := Module.Free.chooseBasis ℤ L
  let b := Module.Free.chooseBasis ℚ U
  rw [C.generated hL e b, trdeg_adjoin_of_ai (C.generators_independent hL hU e b), mk_sum]
  exact congrArg₂ (· + ·) (by simpa using e.mk_eq_rank) (by simpa using b.mk_eq_rank)

end TruthMines.RegulatorFields.Parameters
