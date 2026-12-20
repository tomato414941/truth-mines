module

public import TruthMines.AffineTriples.Induction
public import TruthMines.AffineTriples.Extremal

/-! # A bounded remainder for Green's problem 24 -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

/-- The diagonal contributes exactly the linear term in the finite extremal count.
Both signs of a nonzero step count, for arbitrary finite subsets of the integers. -/
theorem bounded_remainder :
    ∃ C : ℕ, ∀ n : ℕ, n ^ 2 ≤ 3 * (extremal n + n) ∧
      3 * (extremal n + n) ≤ n ^ 2 + C := by
  refine ⟨2 * 10^56,fun n => ⟨extremal_lower n,?_⟩⟩
  obtain ⟨X,hx,h⟩ := attain n
  have H := (estimates X).1.1
  rw [defect,hits_copies,wt,hx,← h,ceiling] at H
  exact_mod_cast (show 3*((extremal n:ℝ)+n) ≤ (n:ℝ)^2+2*10^56 by linarith only [H])

/-- Eventual exact maximum, including the rounding term at multiples of three. -/
theorem eventual_exact :
    ∃ N : ℕ, ∀ n ≥ N, extremal n + n = n^2 / 3 + 1 := by
  sorry

end TruthMines.AffineTriples
