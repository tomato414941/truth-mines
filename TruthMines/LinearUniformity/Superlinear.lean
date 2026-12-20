import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A superlinear obstruction for Green's Problem 89

For every constant C and all sufficiently large integers T there is a subset of
a binary vector space whose restriction to every linear subspace of codimension
at most C T has a nontrivial normalized Fourier coefficient larger than 1/T
in absolute value. This separates linear restrictions from affine restrictions.

See [Green, 100 Open Problems, Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
and [Green and Sanders](https://arxiv.org/abs/1510.08739).
-/

open Filter Module
open scoped Classical

namespace TruthMines.LinearUniformity

abbrev F := ZMod 2

/-- A nonzero binary linear form tests the deviation of the density on its
kernel from the density on the subspace. The sum is left unnormalized. -/
theorem superlinear (C : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ (n : ℕ) (A : Set (Fin n → F)),
      ∀ V : Submodule F (Fin n → F), n ≤ finrank F V + C * T →
        ∃ φ : V →ₗ[F] F, φ ≠ 0 ∧
          (Nat.card V : ℝ) / T <
            |∑ x : V, if (x : Fin n → F) ∈ A then
              (if φ x = 0 then (1 : ℝ) else -1) else 0| := by
  sorry

end TruthMines.LinearUniformity
