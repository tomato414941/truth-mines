module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A limit on local pivot prices for diagonal Ramsey numbers

This is a theorem about a proof method for Erdős problem 77. The quantity
bounded below is the base certified by the price criterion. The theorem
does not give a lower bound for Ramsey numbers.
-/

@[expose] public section

open Real Set

namespace TruthMines.RamseyPriceBarrier

/-- Neither colour can be disposed of by using a single neighbourhood.
Here x is the fraction of the first forbidden order, and p the density
of the first colour. Both inequalities compare normalized log bounds
after decrementing one of the forbidden orders by t. -/
def Eligible (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    F x ≤ (1-t) * F ((x-t)/(1-t)) - t * log p ∧
    F x ≤ (1-t) * F (x/(1-t)) - t * log (1-p)

/-- A relaxation of a pivot plan. The row weight is w and the column
weights are u,v. Each column has a linear support for the profile.
The only price test retained is the necessary inequality from assigning
a single random colour with all scores zero. -/
def Offer (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ w u v a b c d : ℝ, 0 < w ∧ 0 ≤ u ∧ 0 ≤ v ∧
    (∀ y ∈ Icc (0 : ℝ) 1, u * F y ≤ a*y + b*(1-y)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, v * F y ≤ d*y + c*(1-y)) ∧
    exp (-(a+u*log p)/w) + exp (-(c+v*log (1-p))/w) ≤ 1 ∧
    x*(a+d) + (1-x)*(b+c) < (w+u+v)*F x

/-- Allow arbitrary continuous profiles and real plans that can vary
with both parameters. The boundary requirement is weaker than binary
entropy near the endpoints. -/
def Cover (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ x ∈ Icc (0 : ℝ) (1/100), (9/2)*x ≤ F x ∧ (9/2)*x ≤ F (1-x)) ∧
  ∀ x ∈ Ioo (1/100 : ℝ) (99/100), ∀ p ∈ Ioo (0 : ℝ) 1, Eligible F x p → Offer F x p

/-- No cover with these local prices gives an exponential base below 2.692. -/
theorem price_barrier {F : ℝ → ℝ} (h : Cover F) : 2692/1000 < exp (2 * F (1/2)) := by
  sorry

end TruthMines.RamseyPriceBarrier
