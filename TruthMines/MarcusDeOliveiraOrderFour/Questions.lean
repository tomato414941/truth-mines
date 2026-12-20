module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The unrestricted complex order-four determinantal conjecture -/

@[expose] public section

namespace TruthMines.MarcusDeOliveiraOrderFour

open Matrix

/-- A permutation product in the eigenbasis formulation of the conjecture. -/
def vertex (a b : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  ∏ i, (a i + b (σ i))

/-- The full order-four statement, not an assumption used by the flattening lemmas.
The convex hull is over the reals in the complex plane. No spectral restrictions
are imposed. The two equations spell out unitarity to keep the target explicit. -/
def OrderFourConjecture : Prop :=
  ∀ (a b : Fin 4 → ℂ) (U : Matrix (Fin 4) (Fin 4) ℂ),
    U.conjTranspose * U = 1 → U * U.conjTranspose = 1 →
      (diagonal a + U * diagonal b * U.conjTranspose).det ∈
        convexHull ℝ (Set.range (vertex a b))

end TruthMines.MarcusDeOliveiraOrderFour
