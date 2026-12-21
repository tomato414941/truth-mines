module

public import TruthMines.MajorityLayer.Layer

/-!
# One-sided layer bound and majority for mixed modular circuits

Both theorems take the planar tensor inequalities in Prices.lean as an
explicit hypothesis. The existence of these prices is external.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

/-- An exponential lower bound in the mixed model, including an arbitrary
unbounded outer AND or OR. Majority accepts ties. -/
theorem mixed_majority_lower (prices : HasPlanarPrices (ZMod 3))
    {n s : ℕ} (h : ComputesMajority n s) :
    2 ^ (n / 247296) ≤ (s + 2) ^ 32 := by
  sorry

end TruthMines.MajorityLayer
