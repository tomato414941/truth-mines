import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Growth of the scalar von Neumann constant on the tridisc

For every positive integer `t` the worst ratio for degree at most `4^(t^6+1)` is
at least `t/64`. In particular, even on triples of commuting nilpotent contractions
in finite dimension there is no degree-independent bound.
-/

noncomputable section

namespace TruthMines.TridiscGrowth

/-- Ordinary substitution in a scalar polynomial, with factors in coordinate order.
The order is immaterial for the pairwise commuting triples used below. -/
def opEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Fin 3 → E →L[ℂ] E) (p : MvPolynomial (Fin 3) ℂ) : E →L[ℂ] E :=
  ∑ d ∈ p.support, p.coeff d • (T 0 ^ d 0 * T 1 ^ d 1 * T 2 ^ d 2)

/-- A power of log degree lower bound for Paulsen's scalar polynomial inequality
for three commuting contractions (AIM 045). -/
theorem tridisc_growth (t : ℕ) (ht : 0 < t) :
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ 4 ^ (t ^ 6 + 1) ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (t : ℝ) / 64 ≤ ‖opEval T p‖ := by
  sorry

end TruthMines.TridiscGrowth
