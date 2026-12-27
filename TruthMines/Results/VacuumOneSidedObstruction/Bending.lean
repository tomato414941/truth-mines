module

public import TruthMines.Results.VacuumOneSidedObstruction.ObservationBasis
import Mathlib.Tactic.Module

/-! # Bending of the axial wavefront by the exact connection -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

theorem act_add (E : Frame) (v w : Vec) : act E (v+w) = act E v + act E w := by
  ext
  simp [act,mul_add,Finset.sum_add_distrib]

theorem act_smul (E : Frame) (a : ℝ) (v : Vec) : act E (a • v) = a • act E v := by
  ext i
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem add_front {l : ℕ} (x y : Vec) (T : ArrayR l) :
    front (x+y) T = front x T + front y T := by ext; simp [front,add_mul]

theorem smul_front {l : ℕ} (a : ℝ) (x : Vec) (T : ArrayR l) :
    front (a • x) T = a • front x T := by ext; simp [front,mul_assoc]

theorem express_blade {l : ℕ} (x y : Vec) (T : ArrayR l) :
    express basis (blade x y T) = blade (act basis x) (act basis y) (express basis T) := by
  simp only [blade,express_front,express_sub]

theorem basis_M_du (i : I) :
    act basis (act (M i) du) = ex i • X + ey i • Y := by
  simp only [M_du,act_add,act_smul,basis_ex,basis_ey]

set_option maxHeartbeats 750000 in
theorem bending (i : I) :
    express basis (action (M i) P) =
      (2*dr i) • plus + ex i • action Dx plus + ey i • action Dy plus := by
  simp only [P,plus,action_sub,blade_action,unit_action,express_sub,express_add,express_blade,
    basis_unit,basis_M_du,M_ex,M_ey,act_add,act_smul,basis_du,basis_ex,basis_ey,basis_dr,
    Dx_L,Dx_X,Dx_Y,Dy_L,Dy_X,Dy_Y,blade_parallel,express_zero]
  simp only [blade,zero_front,front_zero,add_front,smul_front,front_smul,
    front_add,front_sub,sub_self,zero_add,add_zero]
  module

end RT

end TruthMines.Results.VacuumOneSidedObstruction
