module

public import TruthMines.RegulatorFields.Splitting
public import TruthMines.RegulatorFields.ChangeOfLifts

/-!
# A common row operator for the prime-to-unit ratios

Combine the rational row matrices with the coefficients obtained from
one prime of the normal field. In the product with the centered matrix
the scalar centering terms cancel. The difference from the original
cofactor is a rational unit column in each position.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Data

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (D : Data F p I) (hE : normalClosure ℚ F ℂ_[p] ≤ E)

def common : Matrix I I ℂ_[p] :=
  ∑ g : E ≃ₐ[ℚ] E, coefficient g • (algebraMap ℚ ℂ_[p]).mapMatrix (D.transfer hE g)

variable {ν : ℂ_[p] →ₗ[ℚ] ℚ}
  (hν : ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
    (ν (entry x v) : ℝ) * Real.log (p : ℝ) = NormLog.column x v)

include hν in
lemma common_entry (i j : I) :
    (D.common hE * (algebraMap ℚ ℂ_[p]).mapMatrix (D.base.map ν)) i j =
      ∑ σ : NormLog.Fiber (D.row i).val,
        ∑ g : E ≃ₐ[ℚ] E, coefficient g * (weight (move hE g σ.val (D.gen j)) : ℂ_[p]) := by
  obtain ⟨μ,hμ⟩ := D.transfer_matrix hE hν j
  rw [common, Finset.sum_mul, Matrix.sum_apply]
  simp only [smul_mul_assoc, ← map_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, eq_ratCast, hμ, Rat.cast_sum, Rat.cast_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_coefficients, zero_mul,
    sub_zero]

include hν in
lemma correction_column (j : I) :
    ∃ (t : ℚ) (u : (𝓞 F)ˣ), ∀ i,
      (D.base - D.common hE * (algebraMap ℚ ℂ_[p]).mapMatrix (D.base.map ν)) i j =
        (t : ℂ_[p]) * D.units u i := by
  obtain ⟨t,u,hu⟩ := split_unit hE (D.principal j).unit
  refine ⟨t,u, fun i => ?_⟩
  rw [Matrix.sub_apply, D.common_entry hE hν, base, Matrix.of_apply, units, entry_fiber,
    entry_fiber, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => hu σ.val

end TruthMines.RegulatorFields.Data
