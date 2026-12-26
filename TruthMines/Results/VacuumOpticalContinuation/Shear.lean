module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Stress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trace-free gain for a single expanding direction -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

namespace STF
variable (A B : STF)

/-- Defect in the maximal two-thirds share of the first row. -/
def defect := 2*size A B - 3*gram A B 0 0

theorem formula : defect A B =
    ((A.xx+2*A.yy)^2+A.xy^2+A.xz^2+4*A.yz^2) +
    ((B.xx+2*B.yy)^2+B.xy^2+B.xz^2+4*B.yz^2) := by
  norm_num [defect,size,gram,val,Fin.sum_univ_three]
  ring

/-- The longitudinal flux is controlled by this same defect; in particular
it vanishes on every saturating polarization. -/
theorem gap : |flux A B 0| ≤ defect A B := by
  have id : flux A B 0 = 2 * (A.xy*B.xz-A.xz*B.xy+
      (A.xx+2*A.yy)*B.yz-A.yz*(B.xx+2*B.yy)) := by
    norm_num [flux,val,Fin.sum_univ_three]
    ring
  rw [id,formula,abs_le]
  constructor
  · linarith only [sq_nonneg (A.xy+B.xz),sq_nonneg (A.xz-B.xy),
      sq_nonneg (A.xx+2*A.yy+B.yz),sq_nonneg (B.xx+2*B.yy-A.yz),
      sq_nonneg A.yz,sq_nonneg B.yz]
  · linarith only [sq_nonneg (A.xy-B.xz),sq_nonneg (A.xz+B.xy),
      sq_nonneg (A.xx+2*A.yy-B.yz),sq_nonneg (B.xx+2*B.yy+A.yz),
      sq_nonneg A.yz,sq_nonneg B.yz]

theorem shear {c s : ℝ} (hc : 0 < c) (hs : 2*|s| ≤ c) :
    0 ≤ c*size A B - (4*s)*flux A B 0 + 3*c*stress A B 0 0 := by
  have h : (4*s)*flux A B 0 ≤ 2*c*defect A B := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul (by linarith only [hs]) (gap _ _) (abs_nonneg _) (by positivity)
  unfold defect at h
  simp only [stress,ite_true]
  linarith only [h]

end STF

end TruthMines.Results.VacuumOpticalContinuation
