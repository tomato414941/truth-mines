module

public import TruthMines.Results.AverageTrace.Channel
public import TruthMines.Core.InformationTheory.DeletionChannel

/-!
# Native finite mask specialization

The existing deletion parameter gives exactly the same two Boolean masses as
the ordinary trace experiment. Use that native finite law for the shared
triangular inverse rather than keeping a second recursion.
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open MultiTrace

/-- The weights of the original toss experiment, as a native finite law. -/
def nativeMaskLaw (p : Parameter) : TruthMines.Core.InformationTheory.Law Bool where
  w := p.bit
  nonneg b := (p.bit_pos b).le
  total := p.bit_sum

/-- The old inverse-test vocabulary specializes the shared native inverse. -/
abbrev invTest {ι : Type} (p : Parameter) (f : List ι → ℂ) (x : List ι) : ℂ :=
  TruthMines.Core.InformationTheory.DeletionChannel.inverseTest (nativeMaskLaw p) f x

end

end TruthMines.Results.AverageTrace
