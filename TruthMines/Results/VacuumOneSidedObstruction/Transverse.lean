module

public import TruthMines.Results.VacuumOneSidedObstruction.Axial
import Mathlib.Tactic.Module

/-! # Transverse derivatives and the change of wavefront radius -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

def U : (k : ℕ) → ArrayR (4+k)
  | 0 => 0
  | n+1 => front L (U n) + front X (V n) - front Y (W n)

def Z : (k : ℕ) → ArrayR (4+k)
  | 0 => 0
  | n+1 => front L (Z n) + front X (W n) + front Y (V n)

def C : (k : ℕ) → ArrayR (4+k)
  | 0 => 0
  | n+1 => front L (C n) + front F (V n) + front X (action Dx (V n)) +
      front Y (action Dy (V n))

theorem Ax_U (n : ℕ) : action Ax (U n) = (n:ℝ) • V n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U,show V (n+1) = front L (V n) from rfl]
    simp only [action_add,action_sub,front_action,Ax_L,Ax_X,Ax_Y,Ax_V,Ax_W,ih,
      zero_front,front_zero,front_smul,Nat.cast_succ]
    module

theorem Ay_U (n : ℕ) : action Ay (U n) = -((n:ℝ) • W n) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U,show W (n+1) = front L (W n) from rfl]
    simp only [action_add,action_sub,front_action,Ay_L,Ay_X,Ay_Y,Ay_V,Ay_W,ih,
      zero_front,front_zero,front_smul,front_neg,Nat.cast_succ]
    module

theorem Ax_Z (n : ℕ) : action Ax (Z n) = (n:ℝ) • W n := by
  induction n with
  | zero => simp [Z]
  | succ n ih =>
    rw [Z,show W (n+1) = front L (W n) from rfl]
    simp only [action_add,front_action,Ax_L,Ax_X,Ax_Y,Ax_V,Ax_W,ih,
      zero_front,front_zero,front_smul,Nat.cast_succ]
    module

theorem Ay_Z (n : ℕ) : action Ay (Z n) = (n:ℝ) • V n := by
  induction n with
  | zero => simp [Z]
  | succ n ih =>
    rw [Z,show V (n+1) = front L (V n) from rfl]
    simp only [action_add,front_action,Ay_L,Ay_X,Ay_Y,Ay_V,Ay_W,ih,
      zero_front,front_zero,front_smul,Nat.cast_succ]
    module

theorem Rz_U (n : ℕ) : action Rz (U n) = (3:ℝ) • Z n := by
  induction n with
  | zero => simp [U,Z]
  | succ n ih =>
    rw [U,Z]
    simp only [action_add,action_sub,front_action,Rz_L,Rz_X,Rz_Y,Rz_V,Rz_W,ih,
      zero_front,front_smul,front_neg,neg_front]
    module

theorem Rz_Z (n : ℕ) : action Rz (Z n) = -((3:ℝ) • U n) := by
  induction n with
  | zero => simp [Z,U]
  | succ n ih =>
    rw [Z,U]
    simp only [action_add,front_action,Rz_L,Rz_X,Rz_Y,Rz_V,Rz_W,ih,
      zero_front,front_smul,front_neg,neg_front]
    module

theorem Ax_C (n : ℕ) :
    action Ax (C n) = (n:ℝ) • action Dx (V n) + (2:ℝ) • U n := by
  induction n with
  | zero => simp [C,U]
  | succ n ih =>
    rw [C,U,show V (n+1) = front L (V n) from rfl]
    simp only [action_add,front_add,front_action,Ax_L,Ax_F,Ax_X,Ax_Y,Ax_V,Ax_Dx,Ax_Dy,Dx_L,ih,
      zero_front,front_zero,front_smul,front_neg,Nat.cast_succ]
    module

theorem Ay_C (n : ℕ) :
    action Ay (C n) = (n:ℝ) • action Dy (V n) + (2:ℝ) • Z n := by
  induction n with
  | zero => simp [C,Z]
  | succ n ih =>
    rw [C,Z,show V (n+1) = front L (V n) from rfl]
    simp only [action_add,front_add,front_action,Ay_L,Ay_F,Ay_X,Ay_Y,Ay_V,Ay_Dx,Ay_Dy,Dy_L,ih,
      zero_front,front_zero,front_smul,Nat.cast_succ]
    module

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
