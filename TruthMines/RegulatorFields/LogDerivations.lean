module

public import TruthMines.RegulatorFields.Differentiation
public import TruthMines.RegulatorFields.LocalNorm

/-!
# Derivations on scalar logarithms

Every rational-linear assignment of derivatives to scalar logarithms
of algebraic numbers extends to a derivation on the entire ambient field.
This is where p-adic algebraic independence enters the differential argument.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence PadicLogarithms PadicComplex

variable {p : ℕ} [Fact p.Prime]

lemma derivation_on_logs (W : ℂ_[p] →ₗ[ℚ] ℂ_[p]) :
    ∃ D : Derivation (cpAlg p) ℂ_[p] ℂ_[p],
      ∀ z ∈ Submodule.span ℚ (logs p), D z = W z := by
  obtain ⟨T,ht,hs,hi⟩ := exists_linearIndependent ℚ (logs p)
  choose a ha he hf using fun z : T => ht z.property
  have heq : log ∘ a = (Subtype.val : T → ℂ_[p]) := funext hf
  have hin : AlgebraicIndependent (cpAlg p) (Subtype.val : T → ℂ_[p]) := by
    rw [← heq]
    exact Independence.assembled p T a ha he (heq.symm ▸ hi)
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent hin (fun z => W z)
  refine ⟨D, fun z hz => ?_⟩
  rw [← hs] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hD ⟨z,hz⟩
  | zero => rw [map_zero,map_zero]
  | add z w _ _ hz hw => rw [map_add, map_add, hz, hw]
  | smul a z _ hz => rw [map_rat_smul D, map_rat_smul W, hz]

end TruthMines.RegulatorFields
