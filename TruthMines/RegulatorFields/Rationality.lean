module

public import TruthMines.RegulatorFields.Coordinates
public import TruthMines.RegulatorFields.CofactorRank
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Core
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Rationality of the field of all choices

Let b be the rational dimension of the scalar unit logarithms. A basis
gives b normalized parameters generating the coordinate field. Adjoining
the base determinant now matches the lower bound. Thus these parameters
and the determinant form a system of independent rational generators.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Cardinal
open scoped Classical

lemma mem_span_iff {k K ι : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    (χ : K →ₗ[ℚ] K) (L : IntermediateField k K) (x : ι → K) :
    (∀ i, χ (x i) ∈ L) ↔ ∀ z ∈ Submodule.span ℚ (Set.range x), χ z ∈ L := by
  refine ⟨fun h z hz => ?_, fun h i => h _ (Submodule.subset_span (Set.mem_range_self i))⟩
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact L.add_mem hz hw
  | smul a z _ hz =>
    rw [map_smul, Rat.smul_def]
    exact L.mul_mem (SubfieldClass.ratCast_mem _ _) hz

namespace Data

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I ι : Type} [Fintype I] [DecidableEq I] (D : Data F p I)

omit [DecidableEq I] in
instance finite_unitSpace : Module.Finite ℚ D.unitSpace := by
  obtain ⟨S,hS,hs⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG (𝓞 F)ˣ)
  let f (z : (𝓞 F)ˣ × I) := D.units z.1 z.2
  let T := f '' (S ×ˢ Set.univ)
  rw [Module.Finite.iff_fg, Submodule.fg_def]
  refine ⟨T, (hs.prod (Set.finite_univ (α := I))).image f, le_antisymm ?_ ?_⟩
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u,i⟩,rfl⟩
    change D.units u i ∈ Submodule.span ℚ T
    have hu : u ∈ Submonoid.closure S := by rw [hS]; trivial
    induction hu using Submonoid.closure_induction with
    | mem u hu => exact Submodule.subset_span ⟨(u,i),⟨hu,Set.mem_univ _⟩,rfl⟩
    | one => rw [D.units_one]; exact Submodule.zero_mem _
    | mul u v _ _ hu hv =>
      rw [units, unitVal_mul, entry_mul (unitVal_ne u) (unitVal_ne v)]
      exact Submodule.add_mem _ hu hv

/-- Rational generators with the base determinant in the first position. -/
def parameters (χ : ℂ_[p] →ₗ[ℚ] ℂ_[p]) (b : Module.Basis ι ℚ D.unitSpace) :
    Option ι → ℂ_[p]
  | none => D.base.det
  | some i => χ (b i)

omit [Fintype I] [DecidableEq I] in
lemma span_basis (b : Module.Basis ι ℚ D.unitSpace) :
    Submodule.span ℚ (Set.range fun i => (b i : ℂ_[p])) = D.unitSpace := by
  change Submodule.span ℚ (Set.range (D.unitSpace.subtype ∘ b)) = _
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma generated (χ : ℂ_[p] →ₗ[ℚ] ℂ_[p]) (b : Module.Basis ι ℚ D.unitSpace)
    (hχ : ∀ L : IntermediateField (cpAlg p) ℂ_[p],
      (∀ u i, coord D.base D.units u i ∈ L) ↔ ∀ u i, χ (D.units u i) ∈ L) :
    D.field = adjoin (cpAlg p) (Set.range (D.parameters χ b)) := by
  refine eq_of_forall_ge_iff fun L => ?_
  rw [D.field_le_iff, hχ L, adjoin_le_iff, Set.range_subset_iff]
  have h : (∀ u i, χ (D.units u i) ∈ L) ↔ ∀ i, χ (b i) ∈ L := by
    rw [mem_span_iff χ L (fun i => (b i : ℂ_[p])), D.span_basis b, unitSpace,
      ← mem_span_iff]
    exact ⟨fun H a => H a.1 a.2, fun H u i => H (u,i)⟩
  rw [h]
  exact ⟨fun H i => by cases i with
    | none => exact H.1
    | some j => exact H.2 j, fun H => ⟨H none,fun j => H (some j)⟩⟩

/-- For every basis the same linear map produces independent rational
parameters, with the original determinant as the remaining generator. -/
theorem rational [Nonempty I] :
    ∃ χ : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ {ι : Type} (b : Module.Basis ι ℚ D.unitSpace),
      AlgebraicIndependent (cpAlg p) (D.parameters χ b) ∧
      D.field = adjoin (cpAlg p) (Set.range (D.parameters χ b)) := by
  obtain ⟨χ,hχ⟩ := D.scalar_parameters
  refine ⟨χ, fun {ι} b => ?_⟩
  have he := D.generated χ b hχ
  have : Finite ι := b.linearIndependent.finite
  refine ⟨ai_of_le_trdeg ?_,he⟩
  have hr : #ι = Module.rank ℚ D.unitSpace := by simpa using b.mk_eq_rank
  rw [← he, mk_option, hr]
  exact D.lower

/-- Exact transcendence degree for every number field, including
nonnormal fields and primes with unequal local degrees. -/
theorem trdeg [Nonempty I] :
    Algebra.trdeg (cpAlg p) D.field = Module.rank ℚ D.unitSpace + 1 := by
  obtain ⟨χ,hχ⟩ := D.rational
  obtain ⟨hi,he⟩ := hχ (Module.finBasis ℚ D.unitSpace)
  rw [he, trdeg_adjoin_of_ai hi, mk_option, mk_fin, Module.finrank_eq_rank]

end Data
end TruthMines.RegulatorFields
