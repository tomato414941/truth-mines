module

public import TruthMines.FixedOrderBases.Basic

/-! # The counting constant for directed circulants at every fixed diameter -/

@[expose] public section

namespace TruthMines.FixedOrderBases

/-- At every sufficiently large size budget and every fixed order at least two,
there are cyclic additive bases attaining the counting constant asymptotically. -/
theorem sharp_fixed_order (h : ℕ) (hh : 2 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ IsBasis h A := by
  sorry

end TruthMines.FixedOrderBases
