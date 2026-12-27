module

public import TruthMines.Results.VacuumOneSidedObstruction.Monomials
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The free quadratic and cubic angular modes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

structure Mode where
  a : ℝ
  h : ℝ
  l : ℝ

def angular (d : Mode) (q : Vec) : ℝ :=
  d.a * ((q 2 ^ 2 - q 3 ^ 2) * (1/2)) +
  d.h * ((q 2 ^ 3 - 3*q 2*q 3 ^ 2) * (1/6)) +
  d.l * ((3*q 2 ^ 2*q 3 - q 3 ^ 3) * (1/6))

def gx (d : Mode) (q : Vec) : ℝ :=
  d.a * q 2 + d.h * ((q 2 ^ 2 - q 3 ^ 2) * (1/2)) + d.l * (q 2*q 3)

def gy (d : Mode) (q : Vec) : ℝ :=
  -(d.a*q 3) - d.h * (q 2*q 3) + d.l * ((q 2 ^ 2 - q 3 ^ 2) * (1/2))

def realPart (d : Mode) (q : Vec) := d.a + d.h*q 2 + d.l*q 3
def imagPart (d : Mode) (q : Vec) := -(d.h*q 3) + d.l*q 2

theorem angular_smooth (d : Mode) : ContDiff ℝ ∞ (angular d) := by
  unfold angular
  fun_prop

theorem gx_smooth (d : Mode) : ContDiff ℝ ∞ (gx d) := by unfold gx; fun_prop
theorem gy_smooth (d : Mode) : ContDiff ℝ ∞ (gy d) := by unfold gy; fun_prop

variable (d : Mode) (p : Vec) (i : I)

theorem angular_rate : Rate p i (angular d)
    (gx d p * (if 2 = i then 1 else 0) + gy d p * (if 3 = i then 1 else 0)) := by
  have X := co_rate p i 2
  have Y := co_rate p i 3
  let k := const_rate p i
  have q := (k d.a).mul (((X.pow 2).sub (Y.pow 2)).mul (k (1/2)))
  have s := (k d.h).mul (((X.pow 3).sub (((k 3).mul X).mul (Y.pow 2))).mul (k (1/6)))
  have t := (k d.l).mul (((((k 3).mul (X.pow 2)).mul Y).sub (Y.pow 3)).mul (k (1/6)))
  refine ((q.add s).add t).eq ?_
  unfold gx gy
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem gx_rate : Rate p i (gx d)
    (realPart d p * (if 2 = i then 1 else 0) + imagPart d p * (if 3 = i then 1 else 0)) := by
  have X := co_rate p i 2
  have Y := co_rate p i 3
  let k := const_rate p i
  refine ((((k d.a).mul X).add ((k d.h).mul (((X.pow 2).sub (Y.pow 2)).mul (k (1/2))))).add
    ((k d.l).mul (X.mul Y))).eq ?_
  unfold realPart imagPart
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem gy_rate : Rate p i (gy d)
    (imagPart d p * (if 2 = i then 1 else 0) - realPart d p * (if 3 = i then 1 else 0)) := by
  have X := co_rate p i 2
  have Y := co_rate p i 3
  let k := const_rate p i
  refine (((((k d.a).mul Y).neg).sub ((k d.h).mul (X.mul Y))).add
    ((k d.l).mul (((X.pow 2).sub (Y.pow 2)).mul (k (1/2))))).eq ?_
  unfold realPart imagPart
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end RT

end TruthMines.Results.VacuumOneSidedObstruction
