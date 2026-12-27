module

public import TruthMines.Results.VacuumOneSidedObstruction.Symbol
public import TruthMines.Results.VacuumOneSidedObstruction.Along
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Polynomial variations of a clock with prescribed first nonzero jet -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

def linear (p u q : Vec) := ∑ i, u i * (q i - p i)
def bump (p u : Vec) (n : ℕ) (q : Vec) := linear p u q ^ n / (n.factorial : ℝ)

theorem linear_smooth (p u : Vec) : ContDiff ℝ ∞ (linear p u) :=
  ContDiff.sum fun i _ => contDiff_const.mul ((coord_smooth i).sub contDiff_const)

theorem linear_rate (p u q : Vec) (i : I) : Rate q i (linear p u) (u i) := by
  have h (j : I) := (const_rate q i (u j)).mul ((co_rate q i j).sub (const_rate q i (p j)))
  have hr := (((h 0).add (h 1)).add (h 2)).add (h 3)
  have he : ∑ j, u j * (if j = i then 1 else 0) = u i := by simp [mul_ite]
  rw [Fin.sum_univ_four] at he
  unfold linear
  simp only [Fin.sum_univ_four]
  refine hr.eq ?_
  simp only [zero_mul,zero_add,sub_zero,he]

theorem bump_smooth (p u : Vec) (n : ℕ) : ContDiff ℝ ∞ (bump p u n) :=
  ((linear_smooth p u).pow n).div_const _

@[simp] theorem bump_zero (p u q : Vec) : bump p u 0 q = 1 := by simp [bump]
@[simp] theorem bump_center (p u : Vec) (j : ℕ) : bump p u (j+1) p = 0 := by
  simp [bump,linear]

theorem bump_rate (p u q : Vec) (i : I) (j : ℕ) :
    Rate q i (bump p u (j+1)) (u i * bump p u j q) := by
  unfold bump
  simp only [div_eq_mul_inv]
  refine (((linear_rate p u q i).pow (j+1)).mul (const_rate q i _)).eq ?_
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    mul_zero,add_zero]
  have h : (j : ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem bump_higher (p u q : Vec) (j : ℕ) :
    bump p u (j+1) q = bump p u j q * (linear p u q / ((j:ℝ)+1)) := by
  simp only [bump,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_mul_div_comm,mul_comm (j.factorial:ℝ)]

theorem pure_shift (u : Vec) (m : ℕ) (s : Slots (m+1)) :
    power (m+1) u s = u (s 0) * power m u (Fin.tail s) := by
  simp only [power,Fin.prod_univ_succ,Fin.tail]

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
