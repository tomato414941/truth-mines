module

public import TruthMines.MixedCut.Phase

/-!
# Uniform decay for a simultaneous system in two characteristics
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {n k q r d : ℕ} {ω : ℂ}

theorem mixed_estimate (hc : TernaryBound) (hd : 1 ≤ d) (r : ℕ) :
    MixedEstimate r d := by
  induction r with
  | zero =>
    intro n q ω hw P hP Q hQ
    exact binary_base hc hw hd hP hQ
  | succ r ih =>
    intro n q ω hw P hP Q hQ
    have h1 := rate_nonneg r hd
    have h2 := rate_nonneg (r+1) hd
    apply le_of_sq_le_sq _ (by positivity)
    apply (shift_square _).trans
    apply le_trans (expect_le_expect fun y _ => step_fixed ih hw hP hQ y)
    rw [← mul_expect, size_mean]
    have hh : ((rate r d + 1)/2)^n ≤ (rate (r+1) d ^ n)^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (next_rate r d) n
    rw [mul_pow]
    exact mul_le_mul (by norm_num) hh (by positivity) (by positivity)

theorem joint_estimate (hc : TernaryBound) (hd : 1 ≤ d) (hw : Fifth ω)
    {P : Fin k → Poly n 2} (hP : ∀ i, (P i).totalDegree ≤ r)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    ‖𝔼 x, bit (vals P x = 0 ∧ vals Q x = 0) * ω^x.card‖ ≤
      16 * rate r d ^ n := by
  have he (x : Point n) : bit (vals P x = 0 ∧ vals Q x = 0) * ω^x.card =
      𝔼 a, weighted (linPoly a P) Q ω x := by
    rw [bit_mul, mean_binary, expect_mul, expect_mul]
    apply expect_congr rfl
    intro a _
    rw [weighted, linPoly_value]
    rfl
  simp only [he]
  rw [expect_comm]
  apply mean_bound
  intro a
  exact mixed_estimate hc hd r hw (linPoly_degree a hP) hQ


end TruthMines.MixedCut
