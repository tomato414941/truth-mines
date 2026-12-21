import TruthMines.JacobianConjecture.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Small prime divisors for consecutive reduced degrees of plane Keller pairs
-/

set_option autoImplicit false

namespace TruthMines.JacobianConsecutive

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

/-- In the consecutive case with the smaller multiplier larger than the gap,
that multiplier must have a prime divisor at most half the gap. -/
theorem exclude_consecutive {g m : ℕ} (hg : 0 < g) (hlt : g < m)
    (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*(m+1))
    (h : IsPlanarKellerPair P Q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 2*p ≤ g := by
  sorry

end TruthMines.JacobianConsecutive
