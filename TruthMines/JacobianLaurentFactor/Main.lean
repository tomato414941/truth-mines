import TruthMines.JacobianConjecture.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# No nontrivial Laurent decomposition over the first component
-/

set_option autoImplicit false

namespace TruthMines.JacobianLaurentFactor

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K] [CharZero K] {P Q F G : MvPolynomial (Fin 2) K}

/-- In a plane Keller pair, the second coordinate cannot be a Laurent
polynomial of map degree at least two in a rational function over K(P).
The displayed polynomial identity clears all denominators. -/
theorem no_laurent_factor (h : IsPlanarKellerPair P Q)
    (hf : F ≠ 0) (hg : G ≠ 0) {m n : ℕ} (hn : 0 < n) (hd : 2 ≤ m+n)
    {B : Polynomial K} {A : ℕ → Polynomial K}
    (hb : B ≠ 0) (ht : A (m+n) ≠ 0) (h₀ : 0 < m → A 0 ≠ 0)
    (he : Polynomial.aeval P B * Q * F^m * G^n =
      ∑ i ∈ Finset.range (m+n+1), Polynomial.aeval P (A i) * F^i * G^(m+n-i)) :
    False := by
  sorry

end TruthMines.JacobianLaurentFactor
