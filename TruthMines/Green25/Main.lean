module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Nat


@[expose] public section

open Finset

namespace TruthMines.Green25
noncomputable section

/-- All sums of distinct same-colored integers from 1 through N. -/
def sums {α : Type} (N : ℕ) (c : ℕ → α) : Finset ℕ := by
  classical
  exact (Icc 1 (2 * N)).filter fun s =>
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 N, x ≠ y ∧ c x = c y ∧ x + y = s

open Filter Real

/-- For every positive ε the number of colors needed to push the restricted
sum union below any fixed positive fraction of N is eventually at most
exp((log N)^(2/3 + ε)). Take A = 10 for Green's threshold. -/
theorem green25_ball_coloring (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ exp ((log (N : ℝ)) ^ (2 / 3 + ε)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  sorry

end
end TruthMines.Green25
