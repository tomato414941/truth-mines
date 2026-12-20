import TruthMines.MissingSlot.Model
import TruthMines.MissingSlot.Boost

/-!
# Sharp missing-slot bound for adaptive proposals

A rank-event advantage yields a single-cell test. Saving even the last
proposal on every promised input yields an explicit fixed-context majority.
-/

set_option autoImplicit false

namespace TruthMines.MissingSlot

open Finset
open scoped Classical

variable {s : ℕ} {X W Ω : Type}

/-- For every event D on ranks, the improvement over a uniform rank is
at most s times the largest distinguishing gap of a single-cell test.
Taking the complement gives the opposite inequality as well. -/
theorem rank_extraction [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (δ : ℚ)
    (weak : ∀ ctx, rate P (test S ctx) true ≤ rate P (test S ctx) false + δ) :
    hitRate P S w D ≤ (D.card : ℚ) / (s + 1 : ℚ) + s * δ := by
  sorry

def scale (s : ℕ) : ℕ := 2 * (s * (s+1) + 1)

/-- Any student guaranteed to save the last proposal on permutation
inputs gives a deterministic strict majority of fixed-context tests
which separates all positive and negative instances simultaneously. -/
theorem save_last [Fintype X] [Nonempty X] (hs : 0 < s)
    {n : ℕ} (hn : Fintype.card X ≤ 2^n)
    (label : X → Bool) (w : X → W) (S : Student s X W)
    (win : ∀ σ x, Realizes label σ x → (hit S w σ x).val < s) :
    ∃ l : List (Context s X W), l.length = 2 * ((scale s ^ 2 - 1) * (n+1)) ∧
      ∀ x, l.length < 2 * votes label (test S) l x := by
  sorry

end TruthMines.MissingSlot
