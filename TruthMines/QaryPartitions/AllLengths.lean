module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.Field.Defs

/-!
# Asymptotically sharp partitions and coverings of q-ary spaces
-/

public section

namespace TruthMines.HypercubePartitions.Qary

open Filter Finset

variable (A : Type) [Field A] [Fintype A] [DecidableEq A]

/-- Every sphere of exact radius r sees all colors, with the number of
colors asymptotic to the volume of the closed ball at fixed radius. -/
theorem all_lengths_partitions (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → A) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c := by
  sorry

/-- Sharp upper density through every sufficiently large length,
for every fixed finite field alphabet and every fixed positive radius. -/
theorem all_lengths_coverings (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → A),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) ≤
        (1+ε) * (Fintype.card A : ℝ)^n := by
  sorry

end TruthMines.HypercubePartitions.Qary
