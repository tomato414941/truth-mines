import TruthMines.JacobianIntermediate.Field

/-!
# Reduced degrees of a Keller pair with an elliptic generic fiber
-/

set_option autoImplicit false

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

variable {K : Type*} [Field K]

/-- Suppose K(x,y) over K(P) is presented by a nonsingular Weierstrass
cubic. After lowering the mate by a polynomial in P and removing the
gcd, the first degree is 2 or 3 and the second has a nontrivial divisor
congruent to 1 modulo the first. No shear is used if P's degree does
not divide that of Q. -/
theorem reduced_degree [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) {a b x y : Plane K}
    (ha : a ∈ ground P) (hb : b ∈ ground P)
    (hd : 4*a^3 + 27*b^2 ≠ 0) (he : y^2 = x^3 + a*x + b)
    (hg : IntermediateField.adjoin K ({inc P, x, y} : Set (Plane K)) = ⊤) :
    ∃ B : Polynomial K, (¬ P.totalDegree ∣ Q.totalDegree → B = 0) ∧
      (Q - Polynomial.aeval P B).totalDegree ≤ Q.totalDegree ∧
      ∃ g m n : ℕ, 0 < g ∧ P.totalDegree = g*m ∧
        (Q - Polynomial.aeval P B).totalDegree = g*n ∧
        m.Coprime n ∧ (m = 2 ∨ m = 3) ∧ ∃ k : ℕ, 0 < k ∧ 1+k*m ∣ n := by
  sorry

end TruthMines.JacobianElliptic
