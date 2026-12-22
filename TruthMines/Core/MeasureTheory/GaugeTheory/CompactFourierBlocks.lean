module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

/-!
# Bounded matrix fields on a Hilbert sum

The direct-sum operator associated with a bounded field has exactly the
supremum operator norm of its fibers. Both spaces are existing Mathlib
`lp` types, with exponent two or infinity respectively.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {I : Type*} {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

abbrev BoundedBlocks (H : I → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] :=
  lp (fun i => H i →L[ℂ] H i) ∞

theorem norm_fiber_le (A : BoundedBlocks H) (i : I) (v : H i) :
    ‖A i v‖ ≤ ‖(‖A‖ : ℂ) • v‖ := by
  have hc : ‖(‖A‖ : ℂ)‖ = ‖A‖ := by simp
  rw [norm_smul, hc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero A i) (norm_nonneg v))

def blockOperatorₗ (A : BoundedBlocks H) : lp H 2 →ₗ[ℂ] lp H 2 where
  toFun v := ⟨fun i => A i (v i),
    (lp.memℓp ((‖A‖ : ℂ) • v)).mono' (fun i => by
      change ‖A i (v i)‖ ≤ ‖(‖A‖ : ℂ) • v i‖
      exact norm_fiber_le A i (v i))⟩
  map_add' v w := lp.ext (funext fun i => map_add (A i) (v i) (w i))
  map_smul' c v := lp.ext (funext fun i => map_smul (A i) c (v i))

def blockOperator (A : BoundedBlocks H) : lp H 2 →L[ℂ] lp H 2 :=
  (blockOperatorₗ A).mkContinuous ‖A‖ (fun v => by
    calc
      ‖blockOperatorₗ A v‖ ≤ ‖(‖A‖ : ℂ) • v‖ :=
        lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun i => norm_fiber_le A i (v i))
      _ = ‖A‖ * ‖v‖ := by rw [norm_smul]; simp)

@[simp] theorem blockOperator_apply (A : BoundedBlocks H) (v : lp H 2) (i : I) :
    blockOperator A v i = A i (v i) :=
  rfl

@[simp] theorem blockOperator_single [DecidableEq I] (A : BoundedBlocks H)
    (i : I) (v : H i) : blockOperator A (lp.single 2 i v) = lp.single 2 i (A i v) := by
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [lp.single_apply, hj]

@[simp] theorem norm_blockOperator (A : BoundedBlocks H) :
    ‖blockOperator A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun v => ?_)
    calc
      ‖blockOperator A v‖ ≤ ‖(‖A‖ : ℂ) • v‖ :=
        lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun i => norm_fiber_le A i (v i))
      _ = ‖A‖ * ‖v‖ := by rw [norm_smul]; simp
  · classical
    apply lp.norm_le_of_forall_le (f := A) (C := ‖blockOperator A‖) (norm_nonneg (blockOperator A))
    intro i
    refine ContinuousLinearMap.opNorm_le_bound (A i) (norm_nonneg (blockOperator A)) (fun v => ?_)
    calc
      ‖A i v‖ = ‖lp.single 2 i (A i v)‖ :=
        (lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) i (A i v)).symm
      _ = ‖blockOperator A (lp.single 2 i v)‖ := by rw [blockOperator_single]
      _ ≤ ‖blockOperator A‖ * ‖lp.single 2 i v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖blockOperator A‖ * ‖v‖ := by rw [lp.norm_single (by norm_num)]

variable [∀ i, CompleteSpace (H i)]

theorem blockOperator_star (A : BoundedBlocks H) :
    blockOperator (star A) = star (blockOperator A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change ⟪w, blockOperator (star A) v⟫_ℂ = ⟪w, (blockOperator A).adjoint v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [blockOperator_apply]
  change ⟪w i, (A i).adjoint (v i)⟫_ℂ = ⟪A i (w i), v i⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

def blockOperatorHom : BoundedBlocks H →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  toFun := blockOperator
  map_zero' := ContinuousLinearMap.ext (fun _v => lp.ext (funext fun _ => rfl))
  map_add' _A _B := ContinuousLinearMap.ext (fun _v => lp.ext (funext fun _ => rfl))
  map_smul' _c _A := ContinuousLinearMap.ext (fun _v => lp.ext (funext fun _ => rfl))
  map_mul' _A _B := ContinuousLinearMap.ext (fun _v => lp.ext (funext fun _ => rfl))
  map_star' := blockOperator_star

theorem isometry_blockOperator : Isometry (blockOperator (H := H)) := by
  change Isometry (blockOperatorHom (H := H))
  exact AddMonoidHomClass.isometry_of_norm (blockOperatorHom (H := H)) (fun A =>
    norm_blockOperator A)

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
