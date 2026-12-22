module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Index raising in a tangent basis for a nondegenerate metric
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.ChartMetricGram
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype ι] [DecidableEq ι]
variable (g : PseudoRiemannianMetric I M) (p : M) (b : Module.Basis ι ℝ (TangentSpace I p))
def gram : Matrix ι ι ℝ := fun i j => g.form p (b i) (b j)

omit [DecidableEq ι] in
/-- The Gram matrix is the matrix of the actual index-lowering map. -/
theorem gram_mul (v : TangentSpace I p) : (gram g p b) *ᵥ b.equivFun v =
    fun i => g.form p v (b i) := by
  ext i
  change (∑ j, g.form p (b i) (b j) * b.equivFun v j) = g.form p v (b i)
  calc
    _ = g.form p (b i) (∑ j, b.repr v j • b j) := by
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := by rw [b.sum_repr]; exact g.symmetric p _ _

theorem gram_unit : IsUnit (gram g p b) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a d h
  apply b.equivFun.symm.injective
  let x := b.equivFun.symm a
  let y := b.equivFun.symm d
  have eq (i : ι) : g.form p x (b i) = g.form p y (b i) := by
    have hx := congrFun (gram_mul g p b x) i
    have hy := congrFun (gram_mul g p b y) i
    simp only [x,y,LinearEquiv.apply_symm_apply] at hx hy
    exact hx.symm.trans ((congrFun h i).trans hy)
  apply g.eq_of_form_eq
  intro z
  have h₁ := congrArg (g.form p x) (b.sum_repr z)
  have h₂ := congrArg (g.form p y) (b.sum_repr z)
  change g.form p x z = g.form p y z
  rw [←h₁,←h₂]
  simp only [map_sum,map_smul,eq]

/-- Raising the lowered components recovers all true tangent coordinates, without
assuming the determinant or an inverse matrix as extra data. -/
theorem raise_components (v : TangentSpace I p) :
    (gram g p b)⁻¹ *ᵥ (fun i => g.form p v (b i)) = b.equivFun v := by
  rw [←gram_mul g p b v, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit g p b)), Matrix.one_mulVec]

end TruthMines.Core.Geometry.Lorentzian.ChartMetricGram
