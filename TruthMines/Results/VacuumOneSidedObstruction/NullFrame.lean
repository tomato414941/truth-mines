module

public import TruthMines.Results.VacuumOneSidedObstruction.Mix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Exact change of clock preserving a chosen null ray -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

/-- Parametrization relative to the old normal. The last row differs
from the first by a positive multiple of the old null direction. -/
def boost (z x y h : ℝ) : Frame :=
  ![![(1+z)*h⁻¹,x*h⁻¹,y*h⁻¹,(-z)*h⁻¹],
    ![x,1,0,-x], ![y,0,1,-y],
    ![(1+z)*h⁻¹-h,x*h⁻¹,y*h⁻¹,(-z)*h⁻¹+h]]

def lengthSq (z x y : ℝ) := 1+2*z-x^2-y^2

theorem boost_ident : boost 0 0 0 1 = ident := by
  ext a i
  fin_cases a <;> fin_cases i <;> norm_num [boost,ident]

set_option maxHeartbeats 700000 in
theorem boost_preserves {z x y h : ℝ} (hp : 0 < h) (hn : h^2 = lengthSq z x y) :
    preserves (boost z x y h) := by
  have hz : z = (h^2-1+x^2+y^2)/2 := by unfold lengthSq at hn; linarith
  rw [hz]
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [boost,Fin.sum_univ_four,eta] <;> field_simp <;> ring

theorem boost_normal {z x y h l : ℝ} (hp : 0 < h) (hn : h^2 = lengthSq z x y)
    (a : I) : ∑ b, boost z x y h a b * ![(1+z)*l,(-x)*l,(-y)*l,z*l] b =
      if a = 0 then h*l else 0 := by
  have hz : z = (h^2-1+x^2+y^2)/2 := by unfold lengthSq at hn; linarith
  rw [hz]
  fin_cases a <;>
    norm_num [boost,Fin.sum_univ_four] <;> field_simp <;> ring

def denom (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  along E 0 t p - along E 3 t p

def tiltZ (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  along E 3 t p * (denom E t p)⁻¹
def tiltX (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  -along E 1 t p * (denom E t p)⁻¹
def tiltY (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  -along E 2 t p * (denom E t p)⁻¹
def square (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  lengthSq (tiltZ E t p) (tiltX E t p) (tiltY E t p)
def adapt (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  boost (tiltZ E t p) (tiltX E t p) (tiltY E t p) √(square E t p)

theorem adapt_normal {E : BasisField} {t : Vec → ℝ} {p : Vec}
    (hl : 0 < denom E t p) (hs : 0 < square E t p) (a : I) :
    along (mix (adapt E t) E) a t p =
      if a = 0 then √(square E t p)*denom E t p else 0 := by
  rw [mix_along,← boost_normal (z := tiltZ E t p) (x := tiltX E t p)
    (y := tiltY E t p) (Real.sqrt_pos.mpr hs) (Real.sq_sqrt hs.le)]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun b => adapt E t p a i * b) ?_
  have hz : (1+tiltZ E t p)*denom E t p = along E 0 t p := by
    rw [add_mul,tiltZ,mul_assoc,inv_mul_cancel₀ hl.ne',mul_one,one_mul,denom]
    ring
  fin_cases i
  · exact hz.symm
  all_goals simp [tiltZ,tiltX,tiltY,hl.ne']

end RT

end TruthMines.Results.VacuumOneSidedObstruction
