module

public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A power improvement for Green's problem 43
-/

@[expose] public noncomputable section

open Filter Finset
open scoped Classical

namespace PrimeProgressionUnion

/-- The union in [1,N] of one arbitrary residue class for each prime
in the half-open interval [N^0.51, 2 N^0.51). -/
def covered (N : ℕ) (a : ℕ → ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) N).filter fun n => ∃ p : ℕ, p.Prime ∧
    (N : ℝ) ^ (0.51 : ℝ) ≤ p ∧ (p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ) ∧ (p : ℤ) ∣ n - a p

/-- A lower bound uniform in the residue classes, with exponent 2549/2600 > 0.98. -/
theorem green43_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      c * (N : ℝ) ^ (2549 / 2600 : ℝ) ≤ Real.log N * (covered N a).card := by
  sorry

end PrimeProgressionUnion
