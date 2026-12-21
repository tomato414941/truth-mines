import TruthMines.JacobianF11.Main

set_option autoImplicit false

namespace TruthMines.JacobianDegree28

open MvPolynomial JacobianConjecture

/-- Total degree exclusion for the even part of the column with ratio m/(3m−1).
There are no Newton support or coordinate hypotheses. -/
theorem exclude_even_column {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {m n : ℕ}
    (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    (hp : P.totalDegree = 28 * m) (hq : Q.totalDegree = 28 * n) :
    ¬ IsPlanarKellerPair P Q := by
  sorry

end TruthMines.JacobianDegree28
