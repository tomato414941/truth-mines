module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic

/-!
# Sharp coverage by translates of a random set

The random source is uniform on the exact slice. The quantifiers inside
`HasCoverageProfile` allow all the shifts to be chosen after seeing the entire source.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace RandomTranslateCoverage

variable {N : ℕ} [NeZero N]

/-- Fraction of the cyclic group left uncovered. -/
noncomputable def holes (A B : Finset (ZMod N)) : ℝ :=
  1 - ((A + B).card : ℝ) / N

/-- At each integral budget up to C times the counting bound, the optimal
uncovered fraction is within relative error ε of exp(-k b / N) from below.
The upper bound uses at most b translates, with repetitions allowed and then discarded. -/
def HasCoverageProfile (A : Finset (ZMod N)) (C ε : ℝ) : Prop :=
  ∀ b : ℕ, (A.card : ℝ) * b ≤ C * N →
    (∀ B : Finset (ZMod N), B.card ≤ b →
       (1 - ε) * Real.exp (-((A.card : ℝ) * b / N)) ≤ holes A B) ∧
    ∃ B : Finset (ZMod N), B.card ≤ b ∧
       holes A B ≤ Real.exp (-((A.card : ℝ) * b / N))

/-- Uniform probability on the k-element subsets, used only for k ≤ N. -/
noncomputable def profileProbability (N : ℕ) [NeZero N] (k : ℕ) (C ε : ℝ) : ℝ := by
  classical
  let Ω := (univ : Finset (ZMod N)).powersetCard k
  exact ((Ω.filter (fun A => HasCoverageProfile A C ε)).card : ℝ) / Ω.card

/-- Simultaneous sharp coverage up to a growing budget, including sources
below square-root size. All logarithms are natural. -/
theorem sharp_random_translate_coverage :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, ∀ [NeZero N], k ^ 2 ≤ N →
      ∀ C : ℝ, 1 ≤ C →
      let h := Real.log (Real.log k)
      N * Real.exp (2 * C) * h ^ 20 ≤ (k : ℝ) ^ 2 * Real.log k →
      1 - 1 / h ≤ profileProbability N k C (1 / h) := by
  sorry

end RandomTranslateCoverage
