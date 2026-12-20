module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A positive density of affine copies avoiding an arbitrary pattern
-/

@[expose] public section

namespace AffineMisses

open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- All invertible affine maps a ↦ v - u*a with image of A disjoint from B. -/
def misses (A B : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => z.1 ≠ 0 ∧ ∀ a ∈ A, z.2 - z.1 * a ∉ B

/-- A quantitative version of the dilate gap bound, with an arbitrary
forbidden set B. For an interval B, this counts pairs of dilates and
starting points of gaps, with overlapping gaps allowed. -/
theorem affine_misses (A B : Finset (ZMod p)) (ha : 2 ≤ A.card) (hb : B.Nonempty)
    (r : ℕ) (hr : A.card * (B.card + 1) + 2 * r ≤ 2 * p) :
    r * (r + 1) ≤ (misses A B).card := by
  sorry

end

end AffineMisses
