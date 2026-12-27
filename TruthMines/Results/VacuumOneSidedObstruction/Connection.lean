module

public import TruthMines.Results.VacuumOneSidedObstruction.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Levi-Civita connection of the expanding vacuum ansatz -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def gamma (j : Jet) : I → Mat :=
  let h := j.d * j.r⁻¹
  let m := j.r*(2*j.b^2-j.c)
  let n := j.d*j.b
  let a := -(j.r*j.u)
  let l := -(j.r*j.v)
  ![!![j.b,0,0,0; 0,0,0,0; 0,0,h,0; 0,0,0,h],
    !![m,-j.b,a,l; -j.b,0,0,0; a,0,n,0; l,0,0,n],
    !![a*j.d⁻¹,0,-j.b,0; 0,0,j.r⁻¹,0; -j.b,j.r⁻¹,-j.x,-j.y; 0,0,-j.y,j.x],
    !![l*j.d⁻¹,0,0,-j.b; 0,0,0,j.r⁻¹; 0,0,j.y,-j.x; -j.b,j.r⁻¹,-j.x,-j.y]]

set_option maxHeartbeats 2000000 in
theorem raise_dForm (j : Jet) (hr : j.r ≠ 0) (hd : j.d ≠ 0) (a i l : I) :
    (1/2 : ℝ) * ∑ m, inverse j a m * (dForm j i l m + dForm j l i m - dForm j m i l)
      = gamma j a i l := by
  fin_cases a <;> fin_cases i <;> fin_cases l <;>
    simp [Fin.sum_univ_four,inverse,dForm,gamma,dr,df,db] <;>
    field_simp <;> ring

theorem connection (w : Profile) {p : Vec} (hp : p ∈ domain) (a i l : I) :
    christ (metric w) p a i l = gamma (jet w p) a i l := by
  simp only [christ,Coordinate.christoffel,d_metric w hp,metric_inv w hp]
  exact raise_dForm (jet w p) (r_pos hp).ne' (size_pos w hp).ne' a i l

end RT

end TruthMines.Results.VacuumOneSidedObstruction
