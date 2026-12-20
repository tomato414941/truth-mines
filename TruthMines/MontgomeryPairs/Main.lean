module

public import TruthMines.MontgomeryPairs.Basic

/-!
# Long averages of Montgomery's pair correlation function

This deduction takes the explicit formula, a continuous mean square
and the discrete moments as hypotheses. It concerns ordinates with
multiplicity, and counts every pair of different indices.
-/

@[expose] public section

open Real Filter

namespace TruthMines.MontgomeryPairs

theorem close_pairs {z : Spectrum} (h : WindowInput z) :
    ∃ δ > 0, ∀ᶠ T in atTop, z.closePairs T δ ≤ 0.29295 * mainTerm T := by
  sorry

theorem long_averages {z : Spectrum} (h : WindowInput z)
    (hp : ∀ᶠ T in atTop, ∀ α, 0 ≤ z.statistic T α) :
    (∀ᶠ L in atTop, ∀ᶠ T in atTop, ∀ b, z.average T b L < 1.293) ∧
    (∀ b ≥ 0, ∀ᶠ L in atTop, ∀ᶠ T in atTop, 0.936 < z.average T b L) := by
  sorry

end TruthMines.MontgomeryPairs
