module

public import TruthMines.PrescribedBases.Basic

/-! # The counting constant for all sufficiently large cyclic groups -/

@[expose] public section

namespace TruthMines.PrescribedBases

/-- At every fixed order the counting bound is asymptotically attainable
for every sufficiently large modulus, even with distinct summands. -/
theorem sharp_prescribed (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (ZMod n), Restricted h A ∧
      (A.card : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n := by
  sorry

/-- Asymptotically sharp sets determining all directions in the prime plane. -/
theorem sharp_directions (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ S : Finset (ZMod p × ZMod p), AllDirections S ∧
        (S.card : ℝ) ^ 2 ≤ (2 + ε) * p := by
  sorry

end TruthMines.PrescribedBases
