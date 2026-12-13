module

public import TruthMines.EvenSlicing.Comparison
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Representing a positive functional of mass one
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem represent (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hp : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (h1 : L 1 = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = L f := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => L.map_smul c f.toContinuousMap
      monotone' := by
        intro f g h
        have h0 := hp (g.toContinuousMap - f.toContinuousMap)
          fun x => sub_nonneg.mpr (h x)
        rwa [map_sub, sub_nonneg] at h0 }
  let μ := RealRMK.rieszMeasure Λ
  have he (f : C(X, ℝ)) : (∫ x, f x ∂μ) = L f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,he⟩
  have h := (he 1).trans h1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← Measure.real_def, h, ENNReal.ofReal_one]

end

end TruthMines.WeakSlicing
