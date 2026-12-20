module

public import TruthMines.CyclicTripleBasis.Basic

/-! # The sharp subsequential leading constant for cyclic three-fold bases -/

@[expose] public section

namespace TruthMines.CyclicTripleBasis

/-- Arbitrarily large cyclic groups admit three-fold additive bases
attaining the counting bound up to a factor tending to one. -/
theorem sharp_triple_basis (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ A : Finset (ZMod n),
      IsTripleBasis A ∧ (A.card : ℝ) ^ 3 ≤ (6 + ε) * n := by
  sorry

end TruthMines.CyclicTripleBasis
