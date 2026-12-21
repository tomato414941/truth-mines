module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.MulticolorRamsey.Foundations

/-!
# Exponential growth of the three-color diagonal Ramsey numbers

This module states the eventual exponential upper-bound predicate
`EventualThreeColorUpper b` for the three-color diagonal Ramsey numbers
`R(k, k, k)` (three-color Erdős problem 77), using the repository's symmetric
multicolor Ramsey predicate `TruthMines.MulticolorRamsey.RamseyUpperBound`.

As in `TruthMines.DiagonalRamsey.EventualUpper`, the condition `b ^ k < (n : ℝ) + 1`
is equivalent for natural numbers `n` to `⌊b ^ k⌋ ≤ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThreeColorDiagonalRamsey

/-- An eventual exponential upper bound `R(k, k, k) ≤ ⌊b ^ k⌋` on the three-color
diagonal Ramsey numbers: there exists `K` such that for all `k ≥ K` and all `n`
with `b ^ k < n + 1`, every symmetric `3`-coloring of `K_n` contains a monochromatic
clique of size `k`. -/
def EventualThreeColorUpper (b : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
    TruthMines.MulticolorRamsey.RamseyUpperBound (fun _ : Fin 3 ↦ k) n

theorem EventualThreeColorUpper.mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : EventualThreeColorUpper a) : EventualThreeColorUpper b := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun k n hk hbn ↦ hK k n hk ?_⟩
  exact (pow_le_pow_left₀ ha hab k).trans_lt hbn

end TruthMines.ThreeColorDiagonalRamsey
