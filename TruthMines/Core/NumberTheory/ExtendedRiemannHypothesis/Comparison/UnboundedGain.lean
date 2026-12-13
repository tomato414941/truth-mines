-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

/-!
# Geometric side of the finite comparison

Here we integrate the digit theorem (pulse construction plus high-digit
upgrade) and the assembly theorem.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open Primes

attribute [local instance] readKnowledge

/-- Digit theorem for the comparison with arbitrary cold plane prices. -/
theorem hasDigitCircuits {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J :=
  Clock.digit Fan.splitting Resonance.pulse Q hq sa H J

/-- Geometric construction: any desired lower bound on gain can be
achieved by admissible examples at sufficiently large regular scales.
See `GainLowerBound` for the quantifiers. -/
theorem gainLowerBound : GainLowerBound := by
  intro K _ _ Q hq sa H J
  exact DigitSum.unboundedGain_of_digitCircuits (hasDigitCircuits Q hq sa H J)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
