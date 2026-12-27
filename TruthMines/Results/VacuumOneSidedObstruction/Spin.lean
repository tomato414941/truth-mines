module

public import TruthMines.Results.VacuumOneSidedObstruction.ReferenceCenter
public import TruthMines.Results.VacuumOneSidedObstruction.Probes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The zero-root family with transverse expansion and no acceleration -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def sheet (a b : I) := X a * X b + Y a * Y b

theorem reference_derivative {w : Profile} (h : Centered w) (a i : I) :
    (along (reference w) a (fun q => reference w q 0 i) center +
    ∑ j, ∑ l, christ (metric w) center i j l *
        reference w center a j * reference w center 0 l) =
      (1/2)*(X a * ex i + Y a * ey i) := by
  simp only [normal_stationary h,connection w center_mem,h.data,ref_center h,zero_add]
  fin_cases a <;> fin_cases i <;>
    norm_num [basis,ex,ey,X,Y,Fin.sum_univ_four,gamma,canonical]

theorem spin_reference {w : Profile} (h : Centered w) (a b : I) :
    spin (metric w) (reference w) center a 0 b = (1/2)*sheet a b := by
  unfold spin
  simp_rw [reference_derivative h]
  have he : metric w center = form 0 1 := by
    rw [metric,size,h.time,h.scl]
    norm_num
  rw [he,ref_center h]
  fin_cases a <;> fin_cases b <;>
    norm_num [sheet,basis,ex,ey,X,Y,eta,innerAt,form,Fin.sum_univ_four]

theorem sheet_nonpositive {g : MetricField} {E : BasisField} {p : Vec} {t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ a b, spin g E p a 0 b = t*sheet a b) : nonpositive g E p := by
  intro x y
  norm_num [Fin.sum_univ_three,hs,sheet,X,Y]
  nlinarith [mul_nonneg ht (sq_nonneg (x 2)),mul_nonneg ht (sq_nonneg (y 2))]

theorem tilt_nonpositive {w : Profile} (h : Centered w) {A : BasisField} {t : ℝ}
    (ht : 0 ≤ t) (ha : Tilt (reference w) A center (t • pair Ax Ay)) :
    nonpositive (metric w) A center := by
  apply sheet_nonpositive (t := 1/2+t) (by linarith)
  intro a b
  rw [ha.spin_eq (ref_adm h),spin_reference h]
  fin_cases a <;> fin_cases b <;> norm_num [sheet,pair,Ax_rows,Ay_rows,X,Y]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
