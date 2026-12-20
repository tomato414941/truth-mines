import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Simultaneous Hamming balance in arbitrary binary bases

For any fixed number of coordinate systems and any positive constant times
the standard deviation, a positive fraction of the cube lies in all the
corresponding central regions, uniformly over the bases and translations.
-/

namespace TruthMines.MixedBasisBalance

abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- Hamming distance in the displayed coordinates. -/
def dist {n : ℕ} (x y : Cube n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- No fixed number of translated Hamming balls of radius
`n / 2 - c * √n` in arbitrary separate bases covers the binary cube in large
dimension. Even after including all the antipodal balls, a positive proportion
is missed. The bases and centers can depend on the dimension. -/
theorem simultaneous_balance (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (L : Fin k → Cube n ≃ₗ[ZMod 2] Cube n) (b : Fin k → Cube n),
        δ * (Fintype.card (Cube n) : ℝ) ≤
          ((Finset.univ.filter fun x : Cube n =>
            ∀ i, |(dist (L i x) (b i) : ℝ) - n / 2| < c * Real.sqrt n).card : ℝ) := by
  sorry

end TruthMines.MixedBasisBalance
