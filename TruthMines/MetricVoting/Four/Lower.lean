module

public import TruthMines.MetricVoting.Four.Statement
import TruthMines.MetricVoting.SingletonWitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four candidates, necessity of the extremal-family inequality

We lift arbitrary nonnegative real weights on the five ballot types to a limit
of finite electorates. Each benchmark uses a singleton cut and the same profile.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.Four

open SingletonWitness

private theorem equal_columns (x y z u a b c : ℝ)
    (ht : x + y + z + u = 1)
    (ha : 2 * (1 - x) * a = (1 - x)^2 + y^2 + z^2 + u^2)
    (hb : 2 * (1 - x) * (z + u) * b = (z + u)^2 + z^2 + u^2)
    (hc : (z + u) * c = u) (hs : 0 < z + u) (j : C) :
    2 * column x y z u a b c j = 1 - x^2 - y^2 - z^2 - u^2 := by
  have H : 1 - x = y + z + u := by linarith
  rw [H] at ha hb
  have h1 : (1-a)*(y+z+u) = a*x+(1-b)*(z+u) := by
    have H' : (y+z+u)*(a-y-b*(z+u)) = 0 := by
      linear_combination ha/2 - hb/2
    have hne : y+z+u ≠ 0 := by
      intro hzero
      rw [hzero] at ha
      nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg u, sq_pos_of_pos hs]
    have h0 := (mul_eq_zero.mp H').resolve_left hne
    linear_combination -a * ht - h0
  have h2 : a*x+(1-b)*(z+u) = a*x+b*y+(1-c)*u := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination -hb/2 + u * hc
  have h3 : a*x+b*y+(1-c)*u = a*x+b*y+c*z := by linear_combination -hc
  have hbase : 2*((1-a)*(y+z+u)) = 1-x^2-y^2-z^2-u^2 := by
    linear_combination -ha + (x-y-z-u+1)*ht
  fin_cases j <;> norm_num [column] <;> linarith

theorem necessary {D : ℝ} (hd : Attainable D) : FamilyBound (max D 0) := by
  intro x y z u a b c hu hz hy hx ht hs ha hb hab hc hcu hac e₁ e₂ e₃
  have hpos : 0 < a + b := by
    have hry : 0 < 1 - x := by linarith
    have hpa : 0 < a := by
      by_contra! h
      nlinarith [sq_pos_of_pos hry, sq_nonneg y, sq_nonneg z, sq_nonneg u,
        mul_nonpos_of_nonneg_of_nonpos hry.le h]
    linarith
  have hq : ∀ i, 0 ≤ freq a b c i := by
    have h0 : 0 ≤ 1 - c := by linarith
    have h1 : 0 ≤ a + b + c - 1 := by linarith
    have h2 : 0 ≤ 1 - a - b := by linarith
    intro i
    fin_cases i <;> norm_num [freq] <;> positivity
  have hw : ∀ i : C, 0 ≤ (![x,y,z,u] : C → ℝ) i := by
    intro i
    fin_cases i <;> norm_num <;> linarith
  have E : Equilateral C D := by
    intro V _ _ P hP
    obtain ⟨p,hp⟩ := hd V P hP
    exact ⟨p,fun d hr _ => hp d hr⟩
  obtain ⟨j,hj⟩ := family_test E orders orders_valid _ hw _ hq
  rw [evaluate, equal_columns x y z u a b c ht e₁ e₂ e₃ hs] at hj
  have he := nonpos_of_mul_nonpos_right hj hpos
  linear_combination he + (max D 0 - 1) * ht

end TruthMines.MetricVoting.Four
