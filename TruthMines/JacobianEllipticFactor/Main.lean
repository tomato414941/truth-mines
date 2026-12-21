import TruthMines.JacobianElliptic.Main

/-!
# Elliptic intermediate fields in a plane Keller extension
-/

set_option autoImplicit false

namespace TruthMines.JacobianEllipticFactor

open JacobianConjecture JacobianIntermediate JacobianElliptic

variable {K : Type*} [Field K]

/-- A factorization through a nonsingular cubic over K(P) constrains both
the reduced degrees of the pair and a short equation for the same cubic.
There is no generation hypothesis on the plane field. -/
theorem factor_degree [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) {a b x y : Plane K}
    (ha : a ∈ ground P) (hb : b ∈ ground P)
    (hd : 4*a^3 + 27*b^2 ≠ 0) (he : y^2 = x^3 + a*x + b)
    (hq : inc Q ∈ IntermediateField.adjoin K ({inc P, x, y} : Set (Plane K))) :
    ∃ R : Polynomial K, (¬ P.totalDegree ∣ Q.totalDegree → R = 0) ∧
      (Q - Polynomial.aeval P R).totalDegree ≤ Q.totalDegree ∧
      ∃ g m n : ℕ, 0 < g ∧ P.totalDegree = g*m ∧
        (Q - Polynomial.aeval P R).totalDegree = g*n ∧ m.Coprime n ∧
        ∃ (s : Plane K) (A B : Polynomial K) (u k : ℕ), s ∈ ground P ∧ s ≠ 0 ∧
          baseAt P A = s^4*a ∧ baseAt P B = s^6*b ∧ 0 < k ∧ 1+u*k ∣ n ∧
          ((m = 2 ∧ u = 2 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 3 ∧
              (A.natDegree = 2 ∨ B.natDegree = 3)) ∨
           (m = 2 ∧ u = 4 ∧ A.natDegree = 1 ∧ B.natDegree ≤ 1) ∨
           (m = 3 ∧ u = 3 ∧ A.natDegree ≤ 1 ∧ B.natDegree = 2)) := by
  sorry

end TruthMines.JacobianEllipticFactor
