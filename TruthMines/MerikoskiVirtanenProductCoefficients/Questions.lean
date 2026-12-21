module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! The individual elementary-symmetric coefficient conjecture for a product of
two normal matrices, distinct from the corresponding problem for their sum. -/

@[expose] public section

open Matrix Polynomial

namespace MerikoskiVirtanenProductCoefficients

/-- The coefficient of degree n-m in det(X I + M), i.e. e_m of the eigenvalues
counted with algebraic multiplicity whenever m ≤ n. -/
noncomputable def elemCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (M : Matrix ι ι ℂ) : ℂ :=
  (-M).charpoly.coeff (Fintype.card ι - m)

/-- Merikoski--Virtanen (F_m): both factors are normal but their product
need not be normal. The complex convex hull uses real convex coefficients. -/
def ProductCoefficientConjecture (m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (a b : ι → ℂ) (U : Matrix.unitaryGroup ι ℂ),
    elemCoeff m (Matrix.diagonal a *
      ((U : Matrix _ _ _) * Matrix.diagonal b * star (U : Matrix _ _ _))) ∈
        convexHull ℝ (Set.range fun σ : Equiv.Perm ι =>
          elemCoeff m (Matrix.diagonal fun i => a i * b (σ i)))

/-- The additive core has m+1 entries and each of the m-1 nonidentity
mth roots of unity contributes two spectator entries, for m = k+4. -/
abbrev LiftIndex (k : ℕ) := (Fin 4 ⊕ Fin (k + 1)) ⊕ (Fin 2 × Fin (k + 3))

theorem card_liftIndex (k : ℕ) : Fintype.card (LiftIndex k) = 3 * (k + 4) - 1 := by
  simp [LiftIndex, Fintype.card_sum, Fintype.card_prod]
  omega

/-- Draft target: every fixed product order m ≥ 4 fails in dimension 3m-1. -/
def AllHigherProductOrdersFail : Prop :=
  ∀ k : ℕ, ¬ ProductCoefficientConjecture (k + 4) (LiftIndex k)

end MerikoskiVirtanenProductCoefficients
