/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ComplexMatrixSmoothness.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Componentwise determinant and inverse smoothness on complex manifolds

Apply the ordinary complex matrix calculus in the native finite product
model using Mathlib's entrywise smoothness equivalence.
-/

@[expose] public section
noncomputable section

open scoped ContDiff Manifold

namespace TruthMines.Core.Analysis.ComplexMatrixSmoothness

variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  [TopologicalSpace X] [ChartedSpace H X] [Fintype ι] [DecidableEq ι]
  {n : ℕ∞ω} {M : X → Matrix ι ι ℂ} {x : X}

omit [DecidableEq ι] in
private theorem contMDiffAt_entries
    (hM : ∀ i j, ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => M y i j) x) :
    ContMDiffAt I 𝓘(ℂ, ι → ι → ℂ) n (fun y i j => M y i j) x :=
  contMDiffAt_pi_module_iff.mpr fun i =>
    contMDiffAt_pi_module_iff.mpr (hM i)

/-- Holomorphic determinant using the actual coordinate functions of a matrix. -/
theorem contMDiffAt_det
    (hM : ∀ i j, ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => M y i j) x) :
    ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => (M y).det) x := by
  have hf : ContDiff ℂ n (fun A : ι → ι → ℂ => (show Matrix ι ι ℂ from A).det) :=
    contDiff_det (fun i j => contDiff_apply_apply ℂ i j)
  exact hf.comp_contMDiffAt (contMDiffAt_entries hM)

/-- Holomorphic inverse entries at a point of a nonsingular matrix family,
by composing actual matrix inversion with the component map. -/
theorem contMDiffAt_inv_entry
    (hM : ∀ i j, ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0) (i j : ι) :
    ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => (M y)⁻¹ i j) x := by
  have hf : ContDiffAt ℂ n (fun A : ι → ι → ℂ => (show Matrix ι ι ℂ from A)⁻¹ i j)
      (fun a b => M x a b) :=
    contDiffAt_inv_entry (fun a b => (contDiff_apply_apply ℂ a b).contDiffAt) hdet i j
  exact hf.comp_contMDiffAt (contMDiffAt_entries hM)

end TruthMines.Core.Analysis.ComplexMatrixSmoothness
end
