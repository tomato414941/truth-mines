module

public import TruthMines.Results.VacuumOpticalContinuation.PanelMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Jacobian of the slanted slab -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
namespace Transit
open ConeExample AtlasConnection
open scoped RealInnerProductSpace
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

namespace Frame
variable (B : Frame) {q : V} {τ σ : ℝ}

theorem linear_product (σ : ℝ) (x y : V) :
    η (B.linear σ x) (B.linear σ y) =
      -x 0 * y 0 + x 0 * (σ*(y 1-8*y 2-8*y 3)) + y 0 * (σ*(x 1-8*x 2-8*x 3)) +
        σ^2 * (x 2*y 2 + x 3*y 3) := by
  rw [linear_eval,linear_eval]
  have h2 := B.orth 2 (by decide)
  have h3 := B.orth 3 (by decide)
  have h0 : η T T = -1 := by simp
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,symm T B.ray,
    symm (B.v 2) T,symm (B.v 3) T,symm (B.v 2) B.ray,symm (B.v 3) B.ray,
    B.ray_T,B.null,B.ray_two,B.ray_three,h2,h3,h0,B.gram]
  norm_num
  ring

theorem density (q : V) (hσ : 0 < σ) (y : V) :
    chartVolumeDensity flat.toPseudoRiemannianMetric (B.chartAt q hσ) y = σ^3 := by
  let G := chartGram flat.toPseudoRiemannianMetric (B.chartAt q hσ) y
  have h (i j : Fin 4) : G i j =
      -axes i 0 * axes j 0 + axes i 0 * (σ*(axes j 1-8*axes j 2-8*axes j 3)) +
        axes j 0 * (σ*(axes i 1-8*axes i 2-8*axes i 3)) +
          σ^2 * (axes i 2*axes j 2+axes i 3*axes j 3) := by
    change entry flat (B.chartAt q hσ) i j y = _
    rw [actual_entry flat (B.chart_smooth q hσ) (mem_univ _)]
    unfold chartFrame
    rw [B.column,B.column]
    exact B.linear_product σ _ _
  have h1 (j : Fin 4) : G 1 j = if j = 0 then σ else 0 := by
    fin_cases j <;> norm_num [h,axis]
  have hd : (G.submatrix (1:Fin 4).succAbove (0:Fin 4).succAbove).det = σ^5 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply,Fin.zero_succAbove,
      show (1:Fin 4).succAbove 0 = 0 from rfl,show (1:Fin 4).succAbove 1 = 2 from rfl,
      show (1:Fin 4).succAbove 2 = 3 from rfl]
    norm_num [h,axis,Fin.succ]
    ring
  have hh : G.det = -(σ^3)^2 := by
    rw [Matrix.det_succ_row G 1,Fin.sum_univ_four,h1,h1,h1,h1,hd]
    norm_num
    ring
  change Real.sqrt |G.det| = σ^3
  rw [hh,abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (by positivity)]

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
