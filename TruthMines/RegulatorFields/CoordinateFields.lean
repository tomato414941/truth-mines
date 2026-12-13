module

public import TruthMines.RegulatorFields.Realization

/-!
# Changing the reference cofactor

Over the field of ratios of cofactors, a chosen cofactor differs
from the normalized determinant by an invertible factor. This is
valid for any reference system of prime powers.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private lemma correction_mem {K U : Type} [Field K] [CharZero K] (b : U → I → K) (y : I → K)
    (h : ∃ (t : ℚ) (u : U), ∀ i, y i = (t : K) * b u i) :
    y ∈ Submodule.span ℚ (Set.range b) := by
  obtain ⟨t,u,he⟩ := h
  have hh : y = t • b u := funext fun i => (he i).trans (Rat.smul_def _ _).symm
  rw [hh]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

namespace Data

variable (D : Data F p I)

def ratios : IntermediateField (cpAlg p) ℂ_[p] :=
  adjoin (cpAlg p) (Set.image2 (· / ·) (Set.range D.cofactor) (Set.range D.cofactor))

lemma ratios_le_iff (L : IntermediateField (cpAlg p) ℂ_[p]) :
    D.ratios ≤ L ↔ ∀ u i, coord D.base D.units u i ∈ L := by
  rw [ratios, adjoin_le_iff, ← ratios_mem_iff D.base_ne D.units_one]
  constructor
  · intro h f
    exact h ⟨_,⟨f,D.cofactor_eq f⟩,_,⟨_,(D.cofactor_eq _).trans (shifted_base _ D.units_one)⟩,rfl⟩
  · rintro h _ ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,rfl⟩
    rw [D.cofactor_eq, D.cofactor_eq]
    have hd := L.div_mem (h f) (h g)
    rw [div_div_div_cancel_right₀ D.base_ne] at hd
    exact hd

variable {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma transport :
    (D.common hE).det ≠ 0 ∧ ∃ N : Matrix I I ℚ, N.det ≠ 0 ∧
      ∀ j, (D.base - D.common hE * (algebraMap ℚ ℂ_[p]).mapMatrix N).col j ∈
        Submodule.span ℚ (Set.range D.units) := by
  obtain ⟨X⟩ := realization E
  refine ⟨(D.based_common hE X).ne_zero, D.base.map X.ν, (D.centered_base X.center).2, ?_⟩
  exact fun j => correction_mem _ _ (D.correction_column hE X.center j)

lemma ratios_normalized {χ : ℂ_[p] →ₗ[ℚ] ℂ_[p]}
    (hχ : ∀ u, D.common hE *ᵥ (χ ∘ D.units u) = D.units u)
    (L : IntermediateField (cpAlg p) ℂ_[p]) :
    D.ratios ≤ L ↔ ∀ u i, χ (D.units u i) ∈ L := by
  obtain ⟨hd,N,hn,hc⟩ := D.transport hE
  rw [D.ratios_le_iff, coord_change_iff L D.base_ne hd hn hc]
  have he (u) : coord (D.common hE) D.units u = χ ∘ D.units u := by
    unfold coord
    calc
      _ = (D.common hE)⁻¹ *ᵥ (D.common hE *ᵥ (χ ∘ D.units u)) := by rw [hχ]
      _ = _ := by rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  simp only [he,Function.comp_apply]

lemma base_ratio : D.base.det / (D.common hE).det ∈ D.ratios := by
  obtain ⟨hd,N,hn,hc⟩ := D.transport hE
  exact det_ratio _ D.base_ne hd hn hc ((D.ratios_le_iff _).mp le_rfl)

lemma field_normalized (L : IntermediateField (cpAlg p) ℂ_[p]) :
    D.field ≤ L ↔ (D.common hE).det ∈ L ∧ D.ratios ≤ L := by
  have hd := (D.transport hE).1
  have he := D.base_ratio hE
  rw [D.field_le_iff, ← D.ratios_le_iff]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨?_,h⟩
    have hu := L.div_mem hm (h he)
    rwa [div_div_cancel₀ D.base_ne] at hu
  · rintro ⟨hm,h⟩
    refine ⟨?_,h⟩
    have hu := L.mul_mem (h he) hm
    rwa [div_mul_cancel₀ _ hd] at hu

end Data
end TruthMines.RegulatorFields
