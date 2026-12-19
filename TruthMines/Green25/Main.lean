module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

/-!
# A stretched exponential upper bound for Green's Problem 25

The question concerns the union of the restricted sumsets of the classes
in a partition of [1,N]. We use the equivalent formulation by colorings
and count ordinary integer sums, allowing no diagonal pairs.
-/

@[expose] public section

open Finset Filter Real

namespace TruthMines.Green25

/-- All sums of distinct same-colored integers from 1 through N. -/
noncomputable def sums {α : Type} (N : ℕ) (c : ℕ → α) : Finset ℕ := by
  classical
  exact (Icc 1 (2 * N)).filter fun s =>
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 N, x ≠ y ∧ c x = c y ∧ x + y = s

/-- For every positive ε the number of colors needed to push the restricted
sum union below any fixed positive fraction of N is eventually at most
exp((log N)^(4/5 + ε)). Take A = 10 for Green's threshold. -/
theorem green25_stretched (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ exp ((log (N : ℝ)) ^ (4 / 5 + ε)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  sorry

end TruthMines.Green25
