module

public import TruthMines.Results.VacuumOneSidedObstruction.ConnectionRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Curvature algebra for the expanding wave -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def plusCoef (j : Jet) (e : Extra) := e.ux+j.x*j.u-j.y*j.v
def crossCoef (j : Jet) (e : Extra) := e.uy+j.x*j.v+j.y*j.u

def column (j : Jet) (e : Extra) : I → Mat :=
  let p := j.r * plusCoef j e
  let q := j.r * crossCoef j e
  ![0,0,
    !![0,0,0,0; 0,0,p,q; p*j.d⁻¹,0,0,0; q*j.d⁻¹,0,0,0],
    !![0,0,0,0; 0,0,q,-p; q*j.d⁻¹,0,0,0; -p*j.d⁻¹,0,0,0]]

def components (j : Jet) (e : Extra) (a b i l : I) :=
  (if i = 0 then column j e l a b else 0) - (if l = 0 then column j e i a b else 0)

def halfCurv (j : Jet) (e : Extra) (a b i l : I) :=
  delta j (diffJet j e i) a l b +
    ∑ m, gamma j a i m * gamma j m l b

def pairId (j : Jet) (e : Extra) (i l : I) :=
  ∀ a b, halfCurv j e a b i l - halfCurv j e a b l i = components j e a b i l

theorem pairId.flip {j : Jet} {e : Extra} {i l : I} (h : pairId j e i l) :
    pairId j e l i := by
  intro a b
  rw [← neg_sub (halfCurv j e a b i l),h]
  simp [components]

theorem pairId.refl (j : Jet) (e : Extra) (i : I) : pairId j e i i := by
  intro a b
  simp [components]

local macro "checkPair" : tactic => `(tactic| (
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [halfCurv,components,Fin.sum_univ_four,gamma,delta,diffJet,column,
      dr,df,db,plusCoef,crossCoef] <;> field_simp <;> ring))

section
variable (j : Jet) (e : Extra) (hr : j.r ≠ 0) (hd : j.d ≠ 0)

include hr hd
set_option maxHeartbeats 1600000

/-- The independent pairs of curvature directions. -/
theorem pair01 : pairId j e 0 1 := by checkPair
theorem pair02 : pairId j e 0 2 := by checkPair
theorem pair03 : pairId j e 0 3 := by checkPair
omit hd
theorem pair12 : pairId j e 1 2 := by checkPair
theorem pair13 : pairId j e 1 3 := by checkPair
theorem pair23 : pairId j e 2 3 := by checkPair

include hd
theorem all_pairs (i l : I) : pairId j e i l := by
  have h01 := pair01 j e hr hd
  have h02 := pair02 j e hr hd
  have h03 := pair03 j e hr hd
  have h12 := pair12 j e hr
  have h13 := pair13 j e hr
  have h23 := pair23 j e hr
  fin_cases i <;> fin_cases l <;> first
    | exact pairId.refl j e _
    | assumption
    | apply pairId.flip
      assumption

end

end RT

end TruthMines.Results.VacuumOneSidedObstruction
