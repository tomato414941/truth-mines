module

public import TruthMines.MixedCut.Defs

/-!
# A size bound for mixed covers of majority
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

variable {n r b J t h s w : ℕ}

/-- A single term with no false positives below a cut has exponentially
small mass on the cut. There is no assumption on values above the cut. -/
theorem boundary (hc : TernaryBound) (ht : 1 ≤ t)
    (hs : s * 2^(2*loss b) ≤ 3^t) (hp : Regime n r ((2*t)^h) b J)
    {E : Point n → Prop} [DecidablePred E] (he : Mixed n h s r E)
    (u : ℕ) (hz : ∀ x, E x → u ≤ x.card) :
    2^b * (univ.filter fun x : Point n => E x ∧ x.card = u).card ≤ 2^n := by
  sorry

/-- If w terms cover majority exactly then w is at least 2^b/(n+1).
The binary systems have no size bound, even within a single term. -/
theorem mixed_majority (hc : TernaryBound) (ht : 1 ≤ t)
    (hs : s * 2^(2*loss b) ≤ 3^t) (hp : Regime n r ((2*t)^h) b J)
    {E : Fin w → Point n → Prop} (he : Covers n h s r w E) :
    2^b ≤ (n+1)*w := by
  sorry


end TruthMines.MixedCut
