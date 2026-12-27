/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open Finset MeasureTheory Filter
open scoped BigOperators

noncomputable section

abbrev Spin := ZMod 2

def sign (s : Spin) : ℝ := if s=0 then 1 else -1

@[simp] theorem sign_zero : sign (0 : Spin)=1 := rfl

@[simp] theorem sign_one : sign (1 : Spin)=-1 := by norm_num [sign]

private theorem spin_cases (s : Spin) : s=0 ∨ s=1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem spin_univ : ({0,1} : Finset Spin)=Finset.univ := by
  ext s
  rcases spin_cases s with rfl | rfl <;> simp

theorem sign_add (s t : Spin) : sign (s+t)=sign s*sign t := by
  rcases spin_cases s with rfl | rfl <;> rcases spin_cases t with rfl | rfl <;>
    simp [show (1:Spin)+1=0 by decide]

theorem sign_neg (s : Spin) : sign (-s)=sign s := by
  rcases spin_cases s with rfl | rfl <;> simp [show -(1:Spin)=1 by decide]

theorem sign_sq (s : Spin) : sign s*sign s=1 := by
  rcases spin_cases s with rfl | rfl <;> simp

theorem abs_sign (s : Spin) : |sign s|=1 := by
  rcases spin_cases s with rfl | rfl <;> simp

theorem sum_sign : ∑ s : Spin,sign s=0 := by
  rw [← spin_univ]
  simp

def incrementWeight (ρ : ℝ) (s : Spin) : ℝ := (1+ρ*sign s)/2

theorem incrementWeight_nonneg {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (s : Spin) :
    0 ≤ incrementWeight ρ s := by
  rcases spin_cases s with rfl | rfl <;> simp [incrementWeight] <;> linarith

theorem sum_incrementWeight (ρ : ℝ) : ∑ s : Spin,incrementWeight ρ s=1 := by
  simp only [incrementWeight,add_div,Finset.sum_add_distrib,← Finset.sum_div,
    ← mul_sum,sum_sign,mul_zero,zero_div,Finset.sum_const,Finset.card_univ]
  norm_num

theorem sum_incrementWeight_sign (ρ : ℝ) :
    ∑ s : Spin,incrementWeight ρ s*sign s=ρ := by
  rw [← spin_univ]
  simp [incrementWeight]
  ring

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
