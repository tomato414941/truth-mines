module

public import TruthMines.MajorityLayer.Defs

/-!
# One-sided layer bound and majority for mixed modular circuits

Both theorems take the planar tensor inequalities in Prices.lean as an
explicit hypothesis. The existence of these prices is external.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

/-- At most a fraction (s²+1) / 2^⌊n/247296⌋ of a central layer can be
nonzero for a length-s sum of supported quadratic phases vanishing below it. -/
theorem quadratic_layer_bound {K : Type} [Field K] [NeZero (2 : K)]
    (prices : HasPlanarPrices K) {n w s : ℕ} (hw : n ≤ 3 * w) (hw' : 3 * w ≤ 2 * n)
    {f : Bits n → K} (hf : PhaseSum s f) (hz : ∀ x, weight x < w → f x = 0) :
    hits w f * 2 ^ (n / 247296) ≤ (s ^ 2 + 1) * (layer n w).card := by
  sorry

/-- An exponential lower bound in the mixed model, including an arbitrary
unbounded outer AND or OR. Majority accepts ties. -/
theorem mixed_majority_lower (prices : HasPlanarPrices (ZMod 3))
    {n s : ℕ} (h : ComputesMajority n s) :
    2 ^ (n / 247296) ≤ (s + 2) ^ 32 := by
  sorry

end TruthMines.MajorityLayer
