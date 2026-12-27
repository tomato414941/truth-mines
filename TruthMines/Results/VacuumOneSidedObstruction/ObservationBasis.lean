module

public import TruthMines.Results.VacuumOneSidedObstruction.Center
public import TruthMines.Results.VacuumOneSidedObstruction.Evaluation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Observation frame and connection on the three wave covectors -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def basis : Frame :=
  ![![1,1/2,0,0], ex, ey, ![1,-1/2,0,0]]

@[simp] theorem basis_du : act basis du = L := by
  ext i
  fin_cases i <;> norm_num [basis,du,ex,ey,L,act,Fin.sum_univ_four]

@[simp] theorem basis_dr : act basis dr = F := by
  ext i
  fin_cases i <;> norm_num [basis,dr,ex,ey,F,act,Fin.sum_univ_four]

@[simp] theorem basis_ex : act basis ex = X := by
  ext i
  fin_cases i <;> norm_num [basis,ex,ey,X,act,Fin.sum_univ_four]

@[simp] theorem basis_ey : act basis ey = Y := by
  ext i
  fin_cases i <;> norm_num [basis,ex,ey,Y,act,Fin.sum_univ_four]

theorem basis_unit : express basis unit = unit := by
  ext s
  simp [express,unit]

theorem basis_P : express basis P = plus := by
  simp only [P,plus,blade,express_sub,express_front,basis_du,basis_ex,basis_ey,basis_unit]

theorem basis_Q : express basis Q = cross := by
  simp only [Q,cross,blade,express_add,express_sub,express_front,basis_du,basis_ex,basis_ey,basis_unit]

def M (i : I) : Frame := fun a b => gamma canonical b i a

theorem transport_center {w : Profile} (h : Centered w) (i : I) :
    transport (metric w) center i = M i := by
  ext a b
  rw [transport,connection w center_mem,h.data]
  rfl

theorem M_du (i : I) : act (M i) du = ex i • ex + ey i • ey := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,Fin.sum_univ_four,M,gamma,canonical,du,ex,ey]

theorem M_ex (i : I) : act (M i) ex = dr i • ex + ex i • dr := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,Fin.sum_univ_four,M,gamma,canonical,dr,ex]

theorem M_ey (i : I) : act (M i) ey = dr i • ey + ey i • dr := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,Fin.sum_univ_four,M,gamma,canonical,dr,ey]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
