module

public import TruthMines.Results.ProjectiveChordalCompression.OrthogonalCompression
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! Frobenius-orthogonal axes need not be pre-normalized. This avoids
introducing square roots into the block matrices themselves. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression
open scoped BigOperators InnerProductSpace

theorem attainment_of_axes {k m : ℕ} {ι : Type*} [Fintype ι] {c : ℝ}
    (v : ι → symmetricFrobenius k) (hne : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = 0)
    (hdim : m + Fintype.card ι = k*(k+1)/2)
    (hsec : ∀ x y : Lines k, (∑ j, ⟪v j, symLine x - symLine y⟫_ℝ^2 / ‖v j‖^2) ≤
      (1-c)*dist x y^2) :
    ∃ f : Lines k → Coord m, (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x y, c*dist x y^2 ≤ dist (f x) (f y)^2 := by
  classical
  let u := fun i => NormedSpace.normalize (v i)
  have hu : Orthonormal ℝ u := by
    refine ⟨fun i => NormedSpace.norm_normalize (hne i),?_⟩
    intro i j hij
    change ⟪‖v i‖⁻¹ • v i,‖v j‖⁻¹ • v j⟫_ℝ = 0
    rw [real_inner_smul_left (v i) (‖v j‖⁻¹ • v j) _,real_inner_smul_right (v i) (v j) _,
      horth i j hij,mul_zero,mul_zero]
  apply attainment_of_frame u hu hdim
  intro x y
  refine (le_of_eq ?_).trans (hsec x y)
  apply Finset.sum_congr rfl
  intro i _
  change ⟪‖v i‖⁻¹ • v i, _⟫_ℝ ^ 2 = _
  rw [real_inner_smul_left (v i) (symLine x - symLine y) _,mul_pow,inv_pow,div_eq_inv_mul]

end TruthMines.Results.ProjectiveChordalCompression
