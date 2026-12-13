module

public import TruthMines.RegulatorFields.CommonMatrix
public import TruthMines.RegulatorFields.CenteredReduction
public import TruthMines.RegulatorFields.Columns
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# Realizing all row actions on the same scalar logarithms

One normal envelope supplies the scalar operations, one centered
valuation on the entire space and one specialization. They apply to
every subfield and to all deletions and choices of prime generators.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope PadicComplex
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

structure Realization (E : IntermediateField ℚ ℂ_[p]) where
  ν : ℂ_[p] →ₗ[ℚ] ℚ
  f : (E ≃ₐ[ℚ] E) → ℂ_[p] →ₗ[ℚ] ℂ_[p]
  r : Reduction (cpAlg p) ℂ_[p]
  center : ∀ {F : Type} [Field F] [NumberField F], ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
    (ν (entry x v) : ℝ) * Real.log (p : ℝ) = NormLog.column x v
  action : ∀ g, ∀ {F : Type} [Field F] [NumberField F]
    (hE : normalClosure ℚ F ℂ_[p] ≤ E) (x : F), x ≠ 0 → ∀ σ : F →+* ℂ_[p],
      f g (log (σ x)) =
        entry x (PPlace.ofHom p (move hE g σ)) /
          ((PPlace.ofHom p (move hE g σ)).val.deg : ℂ_[p])
  reduce : ∀ {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ_[p]),
    (∀ i j, M i j ∈ Submodule.span ℚ (logs p)) → M.map ν = 1 → r.Based M.det

lemma realization (E : IntermediateField ℚ ℂ_[p]) [NumberField E] [Normal ℚ E] :
    Nonempty (Realization E) := by
  obtain ⟨ν,hν⟩ := centered p
  obtain ⟨r,hr⟩ := centered_reduction ν
  choose f hf using fun g : E ≃ₐ[ℚ] E => averaged g
  exact ⟨⟨ν, f, r, hν, hf, hr⟩⟩

namespace Data

variable {F : Type} [Field F] [NumberField F] {I : Type} [Fintype I] [DecidableEq I]
  {E : IntermediateField ℚ ℂ_[p]} (D : Data F p I) (hE : normalClosure ℚ F ℂ_[p] ≤ E)
  (X : Realization E)

def good : Submodule ℚ (I → ℂ_[p]) :=
  columns (D.transfer hE) X.f (Submodule.span ℚ (logs p))

lemma good_column {x : F} (hx : x ≠ 0) (hs : ∑ v : PPlace F p, entry x v = 0) :
    (fun i => entry x (D.row i).val) ∈ D.good hE X := by
  refine ⟨fun g => ?_, fun _ => Submodule.subset_span (entry_mem hx _)⟩
  funext i
  rw [rational_mulVec, D.transfer_sum hE g (entry x) hs, Function.comp_apply,
    entry_fiber, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (X.action g hE x hx σ.val).symm

lemma good_units (u : (𝓞 F)ˣ) : D.units u ∈ D.good hE X :=
  D.good_column hE X (unitVal_ne u) (sum_units u p)

lemma good_base (j : I) : D.base.col j ∈ D.good hE X :=
  D.good_column hE X (D.principal j).ne_zero
    (sum_entry (x := Units.mk0 _ (D.principal j).ne_zero) (D.principal j).unit)

variable [NumberField E] [Normal ℚ E]

lemma good_common :
    (∀ j, (D.common hE).col j ∈ D.good hE X) ∧ (D.common hE).map X.ν = 1 := by
  obtain ⟨hu,hn⟩ := D.centered_base X.center
  exact corrected_columns D.units hn hu (D.good_units hE X) (D.good_base hE X)
    (D.correction_column hE X.center)

lemma based_common : X.r.Based (D.common hE).det :=
  X.reduce _ (fun i j => ((D.good_common hE X).1 j).2 i) (D.good_common hE X).2

end Data
end TruthMines.RegulatorFields
