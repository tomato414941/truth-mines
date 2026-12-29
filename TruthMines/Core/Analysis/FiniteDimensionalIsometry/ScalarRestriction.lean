module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Real scalar restriction and finite-rank linear isometries -/

@[expose] public section

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

open Module

/-- Scalar multiplication on a real or complex space is compatible with its restriction to the real
numbers. -/
theorem isScalarTower_restrictScalars (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    IsScalarTower ℝ 𝕜 X :=
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  ⟨fun r c x => by
    change (r • c : 𝕜) • x = algebraMap ℝ 𝕜 r • c • x
    rw [Algebra.smul_def, mul_smul]⟩

/-- A linear isometry of a real or complex space as a real linear isometry. -/
noncomputable def realIsometry {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] : (X ≃ₗᵢ[𝕜] X) →* (X ≃ₗᵢ[ℝ] X) where
  toFun S := { S.toLinearEquiv.restrictScalars ℝ with norm_map' := S.norm_map }
  map_one' := by ext; rfl
  map_mul' S T := by ext; rfl

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem IsFiniteRankIsometry.finiteDimensional_range {g : X ≃ₗᵢ[𝕜] X} (hg : IsFiniteRankIsometry g) :
    FiniteDimensional 𝕜 ((g.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id).range := by
  obtain ⟨M, hMfin, hM⟩ := hg
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rintro _ ⟨y, rfl⟩
  exact hM y

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

theorem IsFiniteRankIsometry.real {g : X ≃ₗᵢ[𝕜] X} (hg : IsFiniteRankIsometry g) :
    IsFiniteRankIsometry (realIsometry g) := by
  obtain ⟨M, hMfin, hM⟩ := hg
  exact ⟨M.restrictScalars ℝ, Module.Finite.trans (R := ℝ) 𝕜 M, hM⟩

@[simp] theorem realIsometry_apply (S : X ≃ₗᵢ[𝕜] X) (x : X) : realIsometry S x = S x := rfl

theorem realIsometry_ne_one {T : X ≃ₗᵢ[𝕜] X} (hT : T ≠ 1) : realIsometry T ≠ 1 := fun h =>
  hT (LinearIsometryEquiv.ext fun x => congrArg (fun S : X ≃ₗᵢ[ℝ] X => S x) h)

theorem isFiniteRankIsometry_realIsometry_of_range {T : X ≃ₗᵢ[𝕜] X}
    (hfin : FiniteDimensional 𝕜
      (LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id))) :
    IsFiniteRankIsometry (realIsometry T) := by
  let M := LinearMap.range ((T.toLinearEquiv : X →ₗ[𝕜] X) - LinearMap.id)
  exact IsFiniteRankIsometry.real (g := T) ⟨M, hfin, fun x => ⟨x, rfl⟩⟩

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
