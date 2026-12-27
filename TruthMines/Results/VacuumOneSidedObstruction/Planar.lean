module

public import TruthMines.Results.VacuumOneSidedObstruction.Products
import Mathlib.Tactic.Module

/-! # Plane polarizations and their first angular derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave
def unit : ArrayR 0 := fun _ => 1

def plus : ArrayR 4 := blade L X (blade L X unit) - blade L Y (blade L Y unit)
def cross : ArrayR 4 := blade L X (blade L Y unit) + blade L Y (blade L X unit)

theorem unit_action (M : Frame) : action M unit = 0 := by
  ext
  simp [action]

theorem act_zero (M : Frame) : act M 0 = 0 := by
  ext
  simp [act]

theorem Ax_plus :
    action Ax plus = 0 := by
  simp only [plus,action_sub,blade_action,unit_action,
    Ax_L,Ax_X,Ax_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,front_sub]

theorem Ay_plus :
    action Ay plus = 0 := by
  simp only [plus,action_sub,blade_action,unit_action,
    Ay_L,Ay_X,Ay_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,front_sub]

theorem Ax_cross :
    action Ax cross = 0 := by
  simp only [cross,action_add,blade_action,unit_action,
    Ax_L,Ax_X,Ax_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,front_sub]

theorem Ay_cross :
    action Ay cross = 0 := by
  simp only [cross,action_add,blade_action,unit_action,
    Ay_L,Ay_X,Ay_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,front_sub]

theorem Rz_plus :
    action Rz (plus) = (2:ℝ) • cross := by
  simp only [plus,cross,action_sub,blade_action,unit_action,
    Rz_L,Rz_X,Rz_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,neg_front,front_neg,front_sub]
  module

theorem Rz_cross :
    action Rz (cross) = -((2:ℝ) • plus) := by
  simp only [cross,plus,action_add,blade_action,unit_action,
    Rz_L,Rz_X,Rz_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,neg_front,front_neg,front_sub]
  module

theorem Ax_Dx_plus :
    action Ax (action Dx (plus)) = (2:ℝ) • plus := by
  simp only [plus,action_add,action_sub,blade_action,unit_action,action_zero,act_zero,blade_parallel,
    Ax_L,Ax_F,Ax_X,Ax_Y,Dx_L,Dx_X,Dx_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,front_add,front_sub]
  module

theorem Ax_Dy_plus :
    action Ax (action Dy (plus)) = -((2:ℝ) • cross) := by
  simp only [plus,cross,action_add,action_sub,blade_action,unit_action,action_zero,act_zero,blade_parallel,
    Ax_L,Ax_F,Ax_X,Ax_Y,Dy_L,Dy_X,Dy_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,front_sub]
  module

theorem Ay_Dx_plus :
    action Ay (action Dx (plus)) = (2:ℝ) • cross := by
  simp only [plus,cross,action_add,action_sub,blade_action,unit_action,action_zero,act_zero,blade_parallel,
    Ay_L,Ay_F,Ay_X,Ay_Y,Dx_L,Dx_X,Dx_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,front_sub]
  module

theorem Ay_Dy_plus :
    action Ay (action Dy (plus)) = (2:ℝ) • plus := by
  simp only [plus,action_add,action_sub,blade_action,unit_action,action_zero,act_zero,blade_parallel,
    Ay_L,Ay_F,Ay_X,Ay_Y,Dy_L,Dy_X,Dy_Y]
  simp only [blade,front_zero,zero_front,sub_self,add_zero,zero_add,front_add,front_sub]
  module

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
