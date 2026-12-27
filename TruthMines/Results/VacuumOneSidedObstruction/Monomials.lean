module

public import TruthMines.Results.VacuumOneSidedObstruction.Lowered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Normalized time monomials with prescribed jets -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def mono (m : ℕ) (p : Vec) : ℝ := p 0 ^ m / (m.factorial : ℝ)

def ratio (m : ℕ) (p : Vec) : ℝ := p 0 / ((m:ℝ)+1)

theorem mono_smooth (m : ℕ) : ContDiff ℝ ∞ (mono m) :=
  ((coord_smooth 0).pow m).div_const _

theorem ratio_smooth (m : ℕ) : ContDiff ℝ ∞ (ratio m) := (coord_smooth 0).div_const _

@[simp] theorem mono_zero (p : Vec) : mono 0 p = 1 := by simp [mono]
@[simp] theorem mono_center (n : ℕ) : mono (n+1) center = 0 := by simp [mono,center]

theorem mono_succ (n : ℕ) (p : Vec) : mono (n+1) p = ratio n p * mono n p := by
  simp only [mono,ratio,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [div_mul_div_comm,mul_comm (p 0)]

theorem mono_rate (m : ℕ) (p : Vec) (i : I) :
    Rate p i (mono (m+1)) (du i * mono m p) := by
  have hd : Rate p i (fun q : Vec => q 0) (du i) := by
    refine (co_rate p i 0).eq ?_
    fin_cases i <;> norm_num [du]
  unfold mono
  simp only [div_eq_mul_inv]
  refine ((hd.pow (m+1)).mul (const_rate p i _)).eq ?_
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one, Nat.add_sub_cancel,
    mul_zero,add_zero]
  have hr : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem mono_stationary (m : ℕ) (p : Vec) (i : I) (hi : i ≠ 0) :
    Rate p i (mono m) 0 := by
  cases m with
  | zero =>
    simpa only [show mono 0 = fun _ => (1:ℝ) from funext mono_zero] using const_rate p i 1
  | succ m =>
    refine (mono_rate m p i).eq ?_
    rw [← du_mul]
    simp [hi]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
