module

public import TruthMines.Results.VacuumOneSidedObstruction.Planar
import Mathlib.Tactic.Module

/-! # Axial derivatives at every order -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

def axial (P : ArrayR 4) : (k : ℕ) → ArrayR (4+k)
  | 0 => P
  | n+1 => front L (axial P n)

abbrev V := axial plus
abbrev W := axial cross

theorem Ax_V (n : ℕ) : action Ax (V n) = 0 := by
  induction n with
  | zero => exact Ax_plus
  | succ n ih =>
    change action Ax (front L (V n)) = _
    simp [front_action,ih]

theorem Ax_W (n : ℕ) : action Ax (W n) = 0 := by
  induction n with
  | zero => exact Ax_cross
  | succ n ih =>
    change action Ax (front L (W n)) = _
    simp [front_action,ih]

theorem Ay_V (n : ℕ) : action Ay (V n) = 0 := by
  induction n with
  | zero => exact Ay_plus
  | succ n ih =>
    change action Ay (front L (V n)) = _
    simp [front_action,ih]

theorem Ay_W (n : ℕ) : action Ay (W n) = 0 := by
  induction n with
  | zero => exact Ay_cross
  | succ n ih =>
    change action Ay (front L (W n)) = _
    simp [front_action,ih]

theorem Rz_V (n : ℕ) : action Rz (V n) = (2:ℝ) • W n := by
  induction n with
  | zero => exact Rz_plus
  | succ n ih =>
    change action Rz (front L (V n)) = (2:ℝ) • front L (W n)
    simp [front_action,ih,front_smul]

theorem Rz_W (n : ℕ) : action Rz (W n) = -((2:ℝ) • V n) := by
  induction n with
  | zero => exact Rz_cross
  | succ n ih =>
    change action Rz (front L (W n)) = -((2:ℝ) • front L (V n))
    simp [front_action,ih,front_smul,front_neg]

theorem Ax_Dx (n : ℕ) : action Ax (action Dx (V n)) = (n+2:ℝ) • V n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_add]; exact Ax_Dx_plus
  | succ n ih =>
    change action Ax (action Dx (front L (V n))) = (((n+1:ℕ):ℝ)+2) • front L (V n)
    simp [front_action,action_add,Ax_V,ih,front_smul]
    module

theorem Ax_Dy (n : ℕ) : action Ax (action Dy (V n)) = -((2:ℝ) • W n) := by
  induction n with
  | zero => exact Ax_Dy_plus
  | succ n ih =>
    change action Ax (action Dy (front L (V n))) = -((2:ℝ) • front L (W n))
    simp [front_action,action_add,Ax_V,ih,front_smul,front_neg]

theorem Ay_Dx (n : ℕ) : action Ay (action Dx (V n)) = (2:ℝ) • W n := by
  induction n with
  | zero => exact Ay_Dx_plus
  | succ n ih =>
    change action Ay (action Dx (front L (V n))) = (2:ℝ) • front L (W n)
    simp [front_action,action_add,Ay_V,ih,front_smul]

theorem Ay_Dy (n : ℕ) : action Ay (action Dy (V n)) = (n+2:ℝ) • V n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_add]; exact Ay_Dy_plus
  | succ n ih =>
    change action Ay (action Dy (front L (V n))) = (((n+1:ℕ):ℝ)+2) • front L (V n)
    simp [front_action,action_add,Ay_V,ih,front_smul]
    module

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
