module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The dimension cost of optimal Hilbert embedding of real and complex matrix orbits

The metric is the Frobenius *orbit metric* for left multiplication by the full
orthogonal or unitary group. In particular, on a single unit row its square is
twice one minus the absolute inner product, not twice one minus its square.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace TruthMines.Results.OptimalMatrixOrbitDimension

abbrev Rect (𝕜 : Type*) (r n : ℕ) := Matrix (Fin r) (Fin n) 𝕜
abbrev Coordinates (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Distance between the actual orbits, as the infimum over the left group.
Over the real field the unitary group here is the orthogonal group. -/
def orbitDistance {𝕜 : Type*} [RCLike 𝕜] {r n : ℕ} (X Y : Rect 𝕜 r n) : ℝ :=
  ⨅ U : Matrix.unitaryGroup (Fin r) 𝕜, ‖X - (U : Matrix (Fin r) (Fin r) 𝕜) * Y‖

/-- Maps on all orbit representatives, explicitly invariant so that they are
exactly maps of the whole quotient. Rescaling fixes the upper Lipschitz
constant to one; the published optimal distortion for these quotients is √2. -/
def AdmitsOptimal (𝕜 : Type*) [RCLike 𝕜] (r n m : ℕ) : Prop :=
  ∃ F : Rect 𝕜 r n → Coordinates m,
    (∀ (U : Matrix.unitaryGroup (Fin r) 𝕜) X,
      F ((U : Matrix (Fin r) (Fin r) 𝕜) * X) = F X) ∧
    ∀ X Y, dist (F X) (F Y) ≤ orbitDistance X Y ∧
      orbitDistance X Y ≤ Real.sqrt 2 * dist (F X) (F Y)

/-- The exact least target dimension for every positive number of rows,
including a single row, with no equivariance or linearity of the embedding
apart from descending to the quotient. -/
def Claim.optimalOrbitDimension : Prop :=
  ∀ r n m : ℕ, 0 < r → 2 ≤ n →
    (AdmitsOptimal ℝ r n m ↔ n * (n + 1) / 2 ≤ m) ∧
    (AdmitsOptimal ℂ r n m ↔ n * n ≤ m)

end TruthMines.Results.OptimalMatrixOrbitDimension
