module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite product deviation bound for the digit statistics -/

@[expose] public section

open Finset Real

namespace TruthMines.Green25

noncomputable section
variable {α : Type} [Fintype α]

/-- At each level we test a bounded statistic, centered on its one-digit mean. -/
def mean (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

def centered (f : α → ℝ) (x : α) := f x - mean f

theorem center_bounds [Nonempty α] {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x, |centered f x| ≤ 1) ∧ (∑ x, centered f x) = 0 := by
  have hp : (0 : ℝ) < Fintype.card α := by positivity
  have hl : 0 ≤ mean f := div_nonneg (sum_nonneg fun x _ => (hf x).1) hp.le
  have hu : mean f ≤ 1 := by
    apply (div_le_iff₀ hp).2
    simpa using sum_le_sum (s := univ) (fun x _ => (hf x).2)
  constructor
  · intro x
    unfold centered
    exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
  · simp only [centered, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean,
      mul_div_cancel₀ _ hp.ne', sub_self]

/-- Exponential Markov estimate with a product of one-coordinate sums. -/
theorem tail_bound (d : ℕ) {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hz : (∑ x, f x) = 0) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (S : Finset (Fin d → α)) (hs : ∀ x ∈ S, d * η ≤ ∑ i, f (x i)) :
    (S.card : ℝ) ≤ (Fintype.card α : ℝ) ^ d * exp (-(d : ℝ) * η^2 / 4) := by
  let t := η / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have hpt (x : α) : exp (t * f x) ≤ t * f x + (t^2 + 1) := by
    have hu : |t * f x| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf x)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hsq
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (hu.trans (by unfold t; linarith)))).2]
  have hmg : (∑ x, exp (t * f x)) ≤ (Fintype.card α : ℝ) * exp (t^2) := by
    refine le_trans (sum_le_sum (fun x _ => hpt x)) ?_
    rw [sum_add_distrib, ← mul_sum, hz, mul_zero, zero_add, sum_const, card_univ,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  have he : (S.card : ℝ) * exp (t * (d * η)) ≤
      ((Fintype.card α : ℝ) * exp (t^2)) ^ d := by
    calc
      _ = ∑ _x ∈ S, exp (t * (d * η)) := by simp
      _ ≤ ∑ x ∈ S, ∏ i, exp (t * f (x i)) := by
        apply sum_le_sum
        intro x hx
        rw [← exp_sum, ← mul_sum]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs x hx) ht)
      _ ≤ ∑ x : Fin d → α, ∏ i, exp (t * f (x i)) :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (∑ x, exp (t * f x)) ^ d := by
        rw [← Fintype.prod_sum (κ := fun _ : Fin d => α) (fun _ x => exp (t * f x))]
        simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hmg d
  apply (mul_le_mul_iff_left₀ (exp_pos (t * (d * η)))).mp
  rw [mul_assoc, ← exp_add]
  rw [mul_pow, ← exp_nat_mul] at he
  convert he using 3
  unfold t
  ring

end
end TruthMines.Green25
