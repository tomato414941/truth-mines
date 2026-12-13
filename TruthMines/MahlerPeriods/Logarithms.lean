module

public import TruthMines.MahlerPeriods.MahlerField
import TruthMines.Core.NumberTheory.Transcendence.Proofs.IndependentLogarithms
import TruthMines.Core.NumberTheory.Transcendence.Fields.Linear
import TruthMines.Core.NumberTheory.Transcendence.Shared.PrimeLogs
import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodBasic
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Logarithms over the field of Mahler values

One side of the disjointness theorem can include every integer base
and every algebraic argument at once. The logarithms on the other
side can be taken with arbitrary branches.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

/-- Rationally independent logarithms of algebraic numbers are
algebraically independent over the entire Mahler field. -/
theorem logs_over_mahlerField {I : Type} {ℓ : I → ℂ}
    (hm : ∀ i, Complex.exp (ℓ i) ∈ qbar) (hi : LinearIndependent ℚ ℓ) :
    AlgebraicIndependent mahlerField ℓ :=
  over_mahlerField (fun i => Curves.log_mem_periodField (hm i))
    (Exponential.LogAI.assembled I ℓ hm hi)

theorem log_over_mahlerField {z : ℂ} (hz : Complex.exp z ∈ qbar) (hn : z ≠ 0) :
    Transcendental mahlerField z := by
  exact (logs_over_mahlerField (ℓ := fun _ : Unit => z) (fun _ => hz)
    (linearIndependent_unique_iff.mpr hn)).transcendental ()

/-- π and the real logarithms of all primes, simultaneously. -/
theorem pi_primeLogs_over_mahlerField :
    AlgebraicIndependent mahlerField (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) fun p => (Real.log (p.val : ℝ) : ℂ)) := by
  let l := fun i : Option Nat.Primes => i.elim tatePeriod primeLog
  have he : ∀ i, Complex.exp (l i) ∈ qbar := by
    rintro (_ | p)
    · simp [l]
    · exact primeLog_mem_logSpace p
  have ha := logs_over_mahlerField he linearIndependent_tatePeriod_primeLog
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  let c : mahlerField :=
    ⟨(2 * Complex.I)⁻¹, mahlerField.inv_mem (mahlerField.mul_mem (by simp)
      (mahlerField.algebraMap_mem (⟨Complex.I, hi⟩ : qbar)))⟩
  have hc : c ≠ 0 := by
    intro heq
    have := congrArg (fun x : mahlerField => (x : ℂ)) heq
    simp [c, Complex.I_ne_zero] at this
  let u := fun i : Option Nat.Primes => i.elim (Units.mk0 c hc) (fun _ => 1)
  have heq : (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) fun p => (Real.log (p.val : ℝ) : ℂ)) = u • l := by
    funext i
    rw [Pi.smul_apply']
    cases i with
    | none =>
      change (Real.pi : ℂ) = Units.mk0 c hc • tatePeriod
      rw [Units.smul_def, Units.val_mk0, IntermediateField.smul_def, smul_eq_mul]
      change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * tatePeriod
      rw [tatePeriod]
      field_simp [Complex.I_ne_zero]
    | some p => simp [u, l, primeLog]
  rw [heq]
  apply ha.of_linearIndependent (ha.linearIndependent.units_smul u)
  intro i
  rw [Pi.smul_apply', Units.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem pi_over_mahlerField : Transcendental mahlerField (Real.pi : ℂ) :=
  pi_primeLogs_over_mahlerField.transcendental none

end TruthMines.MahlerPeriods
