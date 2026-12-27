module

public import TruthMines.Results.VacuumOneSidedObstruction.Vacuum
public import TruthMines.Results.VacuumOneSidedObstruction.Planar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Two polarizations of the lowered curvature -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def du : Vec := ![1,0,0,0]
def ex : Vec := ![0,0,1,0]
def ey : Vec := ![0,0,0,1]

def P : ArrayR 4 := blade du ex (blade du ex unit) - blade du ey (blade du ey unit)
def Q : ArrayR 4 := blade du ex (blade du ey unit) + blade du ey (blade du ex unit)

def bracket (v : Vec) (a b : I) := du a * v b - v a * du b

def down (j : Jet) (e : Extra) (a b l : I) :=
  -j.r * (plusCoef j e * (bracket ex a b * ex l - bracket ey a b * ey l)
    + crossCoef j e * (bracket ex a b * ey l + bracket ey a b * ex l))

set_option maxHeartbeats 1800000 in
theorem lower_column (j : Jet) (e : Extra) (hd : j.d ≠ 0) (a b l : I) :
    ∑ m, form (2*j.r*j.b) j.d a m * column j e l m b = down j e a b l := by
  fin_cases a <;> fin_cases b <;> fin_cases l <;>
    simp [Fin.sum_univ_four,column,form,down,bracket,du,ex,ey] <;> field_simp

theorem du_mul (a : I) (b : ℝ) : (if a = 0 then b else 0) = du a * b := by
  fin_cases a <;> simp [du]

theorem lower_eq (w : Profile) {p : Vec} (hp : p ∈ domain) (a b i l : I) :
    lower (metric w) p a b i l = du i * down (jet w p) (extra w p) a b l
      - du l * down (jet w p) (extra w p) a b i := by
  have h (d : I) : ∑ m, metric w p a m * column (jet w p) (extra w p) d m b =
      down (jet w p) (extra w p) a b d :=
    lower_column (jet w p) (extra w p) (size_pos w hp).ne' a b d
  simp only [lower,curvature_entries w hp,components,du_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← h,← h,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lowered (w : Profile) {p : Vec} (hp : p ∈ domain) :
    base (metric w) p = (-r p) •
      (plusCoef (jet w p) (extra w p) • P + crossCoef (jet w p) (extra w p) • Q) := by
  ext s
  rw [base,lower_eq w hp]
  generalize hn : jet w p = j
  rw [show r p = j.r by rw [← hn]; rfl]
  simp only [down,bracket,P,Q,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,
    blade,front,unit,Fin.tail,Fin.succ_zero_eq_one,
    show (1 : Fin 3).succ = 2 from rfl,show (2 : Fin 3).succ = 3 from rfl,
    show (1 : Fin 2).succ = 2 from rfl]
  ring

end RT

end TruthMines.Results.VacuumOneSidedObstruction
