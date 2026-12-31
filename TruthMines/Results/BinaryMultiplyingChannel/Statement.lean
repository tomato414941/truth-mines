module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: Sending 0.631837 bits each way on Blackwell's binary multiplying channel

Specification for `symmetric_rate` using the shared Core operational definitions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinaryMultiplyingChannel

open Filter TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- At least 0.631837 bits per channel use in each direction on Blackwell's
binary multiplying channel, with arbitrarily small joint average error. -/
def Claim.symmetric_rate : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, (k : ℝ) * (631837 / 1000000) ≤ m ∧ Code m k ε

end TruthMines.Results.BinaryMultiplyingChannel
