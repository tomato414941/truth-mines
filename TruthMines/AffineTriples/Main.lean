module

public import TruthMines.AffineTriples.Basic

/-! # A bounded remainder for Green's problem 24 -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

/-- The diagonal contributes exactly the linear term in the finite extremal count. -/
theorem bounded_remainder :
    ∃ C : ℕ, ∀ n : ℕ, n ^ 2 ≤ 3 * (extremal n + n) ∧
      3 * (extremal n + n) ≤ n ^ 2 + C := by
  sorry

end TruthMines.AffineTriples
