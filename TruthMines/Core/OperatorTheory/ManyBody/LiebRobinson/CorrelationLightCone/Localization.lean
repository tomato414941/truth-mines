module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix.Norms.L2Operator
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

noncomputable def retainedExpectation (X : Finset ι) (A : SpinOp d) : SpinOp d :=
  let e := splitSpinSites d X
  spinLift X ((Fintype.card (WordOff d X) : ℂ)⁻¹ • partialTraceRight (Matrix.reindex e e A))

theorem retainedExpectation_supported (X : Finset ι) (A : SpinOp d) :
    SupportedOn X (retainedExpectation X A) := by
  unfold retainedExpectation
  exact ⟨_, rfl⟩

theorem retainedExpectation_lift (hd : ∀ i, 0 < d i) (X : Finset ι)
    (B : Kitaev.Op (WordOn d X)) :
    retainedExpectation X (spinLift X B) = spinLift X B := by
  let e := splitSpinSites d X
  let _ : Nonempty (WordOff d X) := ⟨fun i => ⟨0, hd i.1⟩⟩
  have hE : Matrix.reindex e e (spinLift X B) = B ⊗ₖ (1 : Kitaev.Op (WordOff d X)) := by
    ext i j
    change (B ⊗ₖ (1 : Kitaev.Op (WordOff d X))) (e (e.symm i)) (e (e.symm j)) = _
    simp
  have hcard : (Fintype.card (WordOff d X) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (WordOff d X) ≠ 0)
  change spinLift X ((Fintype.card (WordOff d X) : ℂ)⁻¹ •
    partialTraceRight (Matrix.reindex e e (spinLift X B))) = spinLift X B
  rw [hE, partialTraceRight_kronecker, Matrix.trace_one, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

theorem retainedExpectation_fixes (hd : ∀ i, 0 < d i) {X : Finset ι} {A : SpinOp d}
    (hA : SupportedOn X A) : retainedExpectation X A = A := by
  obtain ⟨B, rfl⟩ := hA
  exact retainedExpectation_lift hd X B

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
