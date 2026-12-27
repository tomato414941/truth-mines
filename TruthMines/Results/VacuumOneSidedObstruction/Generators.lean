module

public import TruthMines.Results.VacuumOneSidedObstruction.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The two transverse null rotations and the rotation of the wave axis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

def L : Vec := ![1,0,0,1]
def F : Vec := ![1/2,0,0,-1/2]
def X : Vec := ![0,1,0,0]
def Y : Vec := ![0,0,1,0]

def Bx : Frame := ![X,![1,0,0,0],0,0]
def By : Frame := ![Y,0,![1,0,0,0],0]
def Dx : Frame := ![0,![0,0,0,1],0,-X]
def Dy : Frame := ![0,0,![0,0,0,1],-Y]
def Rz : Frame := ![0,-Y,X,0]

def Ax := Bx - Dx
def Ay := By - Dy

theorem Ax_rows : Ax = ![X,![1,0,0,-1],0,X] := by
  funext i j
  fin_cases i <;> norm_num [Ax,Bx,Dx,X]
  all_goals fin_cases j <;> norm_num [Ax,Bx,Dx,X]

theorem Ay_rows : Ay = ![Y,0,![1,0,0,-1],Y] := by
  funext i j
  fin_cases i <;> norm_num [Ay,By,Dy,Y]
  all_goals fin_cases j <;> norm_num [Ay,By,Dy,Y]

@[simp] theorem Ax_L : act Ax L = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Ax_rows,L,X,Fin.sum_univ_four]

@[simp] theorem Ax_F : act Ax F = X := by
  funext i
  fin_cases i <;> norm_num [act,Ax_rows,F,X,Fin.sum_univ_four]

@[simp] theorem Ax_X : act Ax X = L := by
  funext i
  fin_cases i <;> norm_num [act,Ax_rows,X,L,Fin.sum_univ_four]

@[simp] theorem Ax_Y : act Ax Y = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Ax_rows,Y,X,Fin.sum_univ_four]

@[simp] theorem Ay_L : act Ay L = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Ay_rows,L,Y,Fin.sum_univ_four]

@[simp] theorem Ay_F : act Ay F = Y := by
  funext i
  fin_cases i <;> norm_num [act,Ay_rows,F,Y,Fin.sum_univ_four]

@[simp] theorem Ay_X : act Ay X = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Ay_rows,X,Y,Fin.sum_univ_four]

@[simp] theorem Ay_Y : act Ay Y = L := by
  funext i
  fin_cases i <;> norm_num [act,Ay_rows,Y,L,Fin.sum_univ_four]

@[simp] theorem Dx_L : act Dx L = X := by
  funext i
  fin_cases i <;> norm_num [act,Dx,L,X,Fin.sum_univ_four]

@[simp] theorem Dx_X : act Dx X = F - (1/2:ℝ) • L := by
  funext i
  fin_cases i <;> norm_num [act,Dx,X,F,L,Fin.sum_univ_four]

@[simp] theorem Dx_Y : act Dx Y = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Dx,Y,X,Fin.sum_univ_four]

@[simp] theorem Dy_L : act Dy L = Y := by
  funext i
  fin_cases i <;> norm_num [act,Dy,L,Y,Fin.sum_univ_four]

@[simp] theorem Dy_X : act Dy X = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Dy,X,Y,Fin.sum_univ_four]

@[simp] theorem Dy_Y : act Dy Y = F - (1/2:ℝ) • L := by
  funext i
  fin_cases i <;> norm_num [act,Dy,Y,F,L,Fin.sum_univ_four]

@[simp] theorem Rz_L : act Rz L = 0 := by
  funext i
  fin_cases i <;> norm_num [act,Rz,L,X,Y,Fin.sum_univ_four]

@[simp] theorem Rz_X : act Rz X = Y := by
  funext i
  fin_cases i <;> norm_num [act,Rz,X,Y,Fin.sum_univ_four]

@[simp] theorem Rz_Y : act Rz Y = -X := by
  funext i
  fin_cases i <;> norm_num [act,Rz,Y,X,Fin.sum_univ_four]

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
