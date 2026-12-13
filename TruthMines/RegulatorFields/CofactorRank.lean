module

public import TruthMines.RegulatorFields.Regulator
public import TruthMines.RegulatorFields.LogPaths
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The independent part of the variable cofactor field

We count the rational rank of *scalar* logarithms, allowing arbitrary
relations between different places and different units. There is no
splitting or normality hypothesis.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Data

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField Matrix IntermediateField Cardinal

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I ι : Type} [Fintype I] [DecidableEq I] (D : Data F p I)

lemma variations_mem (N : Matrix I I (cpAlg p)) (s : ι → (𝓞 F)ˣ × I) (j : Option ι) :
    variations ((algebraMap (cpAlg p) ℂ_[p]).mapMatrix N) D.base D.units s j ∈ D.field := by
  obtain ⟨hd,hb⟩ := (D.field_le_iff D.field).mp le_rfl
  cases j with
  | none => exact hd
  | some j =>
    rw [variations, ← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr D.base_ne)]
    apply D.field.sum_mem
    intro i _
    exact D.field.mul_mem (D.field.algebraMap_mem _) (D.field.mul_mem hd (hb _ _))

/-- Any rationally independent list of scalar unit entries gives as
many algebraically independent single-column increments after a fixed
algebraic change of coordinates, jointly with the original determinant. -/
theorem independent_variations [Nonempty I] :
    ∃ N : Matrix I I (cpAlg p), N.det ≠ 0 ∧
      ∀ {ι : Type} (s : ι → (𝓞 F)ˣ × I),
        LinearIndependent ℚ (fun j => D.units (s j).1 (s j).2) →
        AlgebraicIndependent (cpAlg p)
          (variations ((algebraMap (cpAlg p) ℂ_[p]).mapMatrix N) D.base D.units s) := by
  obtain ⟨ν,hν,hd⟩ := D.center_matrix
  refine ⟨D.base.map ν, hd, fun {_} s h => ?_⟩
  exact log_variations_independent D.base D.units s
    (fun _ j => entry_mem (D.principal j).ne_zero _)
    (fun u _ => entry_mem (unitVal_ne u) _) ν hν hd h

/-- All choices of generators contribute at least one transcendence
degree per independent scalar logarithm of ordinary units, on top of
one for the cofactor itself. -/
theorem lower [Nonempty I] :
    Module.rank ℚ D.unitSpace + 1 ≤ Algebra.trdeg (cpAlg p) D.field := by
  let b := fun t : (𝓞 F)ˣ × I => D.units t.1 t.2
  obtain ⟨T,ht,hs,hi⟩ := exists_linearIndependent ℚ (Set.range b)
  choose s h using fun x : T => ht x.property
  have he : LinearIndependent ℚ (fun j : T => D.units (s j).1 (s j).2) := by
    change LinearIndependent ℚ (b ∘ s)
    rw [show b ∘ s = (id ∘ (Subtype.val : T → ℂ_[p])) from funext h]
    exact hi
  obtain ⟨N,_,hN⟩ := D.independent_variations
  let x (j : Option T) : D.field := ⟨_, D.variations_mem N s j⟩
  have hx : AlgebraicIndependent (cpAlg p) x := .of_comp D.field.val (hN s he)
  have hr : Module.rank ℚ D.unitSpace = #T := by
    unfold unitSpace
    rw [← hs, rank_span_set hi]
  rw [hr, ← Cardinal.mk_option]
  exact hx.cardinalMk_le_trdeg

end TruthMines.RegulatorFields.Data
