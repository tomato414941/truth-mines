import TruthMines.JacobianF11.Main

set_option autoImplicit false

namespace TruthMines.JacobianDegreeColumn

open MvPolynomial JacobianConjecture

/-- The gcd of the total degrees in ratio m : (3m−1), for even m ≥ 2, is at least 35.
There are no Newton support or coordinate hypotheses. -/
theorem exclude_even_column {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {m n g : ℕ} (hg : 0 < g) (hu : g ≤ 34)
    (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    (hp : P.totalDegree = g * m) (hq : Q.totalDegree = g * n) :
    ¬ IsPlanarKellerPair P Q := by
  sorry

end TruthMines.JacobianDegreeColumn
