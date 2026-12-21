import TruthMines.JacobianConjecture.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Total degrees just above a ratio of two
-/

set_option autoImplicit false

namespace TruthMines.JacobianDoubleGap

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

/-- If the second degree is just above twice the first, the remainder
divides the first degree and the quotient has a small prime factor. -/
theorem small_remainder {a t : ℕ} (ht : 0 < t) (hgap : 2*t^2 < a)
    (hp : P.totalDegree = a) (hq : Q.totalDegree = 2*a+t)
    (h : IsPlanarKellerPair P Q) :
    t ∣ a ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a/t ∧ 3*p ≤ t := by
  sorry

end TruthMines.JacobianDoubleGap
