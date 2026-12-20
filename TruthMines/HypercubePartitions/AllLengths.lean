import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Partitions into covering codes at every sufficiently large length

See Green, *100 Open Problems*, Problem 40 (last two remarks), and
Östergård, *A coloring problem in Hamming spaces*.
-/

namespace TruthMines.HypercubePartitions

open Filter Finset

/-- At every sufficiently large binary length there is a coloring in which
each sphere of radius exactly `r` sees every color. The number of colors
matches even the volume bound for the closed ball up to any fixed loss. -/
theorem all_lengths_partitions (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → ZMod 2) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c := by
  sorry

/-- The optimal binary covering density tends to one through all lengths
at every fixed positive radius, allowing arbitrary sets of centers. -/
theorem all_lengths_coverings (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → ZMod 2),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) ≤ (1+ε) * 2^n := by
  sorry

end TruthMines.HypercubePartitions
