import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Basic

/-!
# An L² estimate for reciprocal progressions

The reciprocal average in Theorem 3.1 of Bourgain and Chang, *Nonlinear Roth
type theorems in finite fields*, with an arbitrary nonzero numerator and
decay exponent 1/6. We use counting measure and raise the estimate to the
sixth power to state it without fractional powers.
-/

namespace TruthMines.ReciprocalRoth

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The unnormalized sum at x minus q times the product of means.
The value y = 0 is excluded. -/
noncomputable def discrepancy (c : F) (f g : F → ℂ) (x : F) : ℂ :=
  (∑ y ∈ Finset.univ.erase (0 : F), f (x + y) * g (x + c / y)) -
    (∑ u, f u) * (∑ v, g v) / Fintype.card F

/-- With normalized counting measure and the average divided by q, the
L² discrepancy is at most 10 q^(-1/6) times the two L² norms. -/
theorem reciprocal_roth (c : F) (hc : c ≠ 0) (f g : F → ℂ) :
    (∑ x, Complex.normSq (discrepancy c f g x)) ^ 3 ≤
      10 ^ 6 * (Fintype.card F : ℝ) ^ 2 *
        ((∑ x, Complex.normSq (f x)) * ∑ x, Complex.normSq (g x)) ^ 3 := by
  sorry

end TruthMines.ReciprocalRoth
