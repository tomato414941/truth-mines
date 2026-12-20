import TruthMines.Green87LowerMeasure.Process

noncomputable section
namespace Green87

/-- A lower bound uniform in every sufficiently long horizon, in the
normalized m = 0 summand of the Green–Sawhney lower measure (15.24). -/
theorem lowerMeasure_concentration (n L : ℕ) (hn : 1 ≤ n) (hL : 160 + 100*n ≤ L)
    (c : ℝ) (hc : c ≤ 1) :
    (1/3 : ℝ)^160 * ((1/2 : ℝ)^18)^n ≤ walk (payoff n c) L 0 [] := by
  sorry

end Green87
