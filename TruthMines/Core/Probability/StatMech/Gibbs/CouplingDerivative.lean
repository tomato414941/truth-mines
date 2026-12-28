/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differentiation of a compact Boltzmann integral

On a compact configuration space with finite reference measure, continuity
of the observable and potential gives a uniform local integrable bound for
the coupling derivative. Both the shifted and unshifted Wilson weights use
this one compact domination argument.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Set
open scoped Topology

/-- Differentiate a compact Boltzmann integral with a continuous potential. -/
theorem hasDerivAt_compact_exp_integral {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F A : X → ℝ}
    (hF : Continuous F) (hA : Continuous A) (β : ℝ) :
    HasDerivAt (fun b : ℝ => ∫ x, F x * Real.exp (b * A x) ∂μ)
      (∫ x, (F x * A x) * Real.exp (β * A x) ∂μ) β := by
  let G : ℝ → X → ℝ := fun b x => F x * Real.exp (b * A x)
  let G' : ℝ → X → ℝ := fun b x => (F x * A x) * Real.exp (b * A x)
  have hG_c : ∀ b : ℝ, Continuous (G b) := fun b =>
    hF.mul (Real.continuous_exp.comp (continuous_const.mul hA))
  have hG'_joint : Continuous (fun p : ℝ × X => G' p.1 p.2) :=
    ((hF.comp continuous_snd).mul (hA.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_fst.mul (hA.comp continuous_snd)))
  have hDG : ∀ (x : X) (b : ℝ), HasDerivAt (fun s => G s x) (G' b x) b := by
    intro x b
    have hlin : HasDerivAt (fun s : ℝ => s * A x) (A x) b := by
      simpa using (hasDerivAt_id b).mul_const (A x)
    have hmul := hlin.exp.const_mul (F x)
    convert hmul using 1
    dsimp only [G']; ring
  have hCpt := (isCompact_closedBall β 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set X))
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hG'_joint.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := G) (F' := G') (s := Metric.ball β 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun b => (hG_c b).aestronglyMeasurable)
    ((hG_c β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hG'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x b hb => hC (b, x) ⟨Metric.ball_subset_closedBall hb, mem_univ x⟩)
    (integrable_const C)
    (Eventually.of_forall fun x b _ => hDG x b)).2

end TruthMines.Core.Probability.StatMech
