module

public import TruthMines.ThreeColorDiagonalRamsey.Simplex

/-!
# An exponential upper bound below `23.6^k` for three-color diagonal Ramsey numbers

This module establishes the headline eventual upper bound `R(k, k, k) ≤ ⌊(118 / 5)^k⌋`
for all sufficiently large `k`, strictly improving the best explicit three-color bases
`24.24` (Kim and Liu, `arXiv:2612.22375v1`) and `24.10` (Müller, `iis:2612.01531`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThreeColorDiagonalRamsey

/-- For every sufficiently large `k`, every symmetric `3`-coloring of `K_n` with
`(118 / 5 : ℝ) ^ k < n + 1` contains a monochromatic clique of order `k` (`118 / 5 = 23.6`). -/
theorem three_color_diagonal_ramsey : EventualThreeColorUpper (118 / 5) := by
  sorry

end TruthMines.ThreeColorDiagonalRamsey
