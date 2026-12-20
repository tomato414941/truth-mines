import TruthMines.PlaneValueSemigroup.Defs

/-!
# Recovering the plane Jacobian from initial exponents
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture

variable {K : Type*} [Field K] [CharZero K]

/-- Existence of a finite disjoint decomposition and its intrinsic Jacobian shift. -/
theorem jacobian_shift (o : MonomialOrder (Fin 2)) (P Q : Plane K)
    (h : jacobianBracket P Q ≠ 0) :
    (∃ v B M, Frame (values o P Q) (o.degree P) v B M) ∧
    ∀ u v B M, Frame (values o P Q) u v B M →
      M + o.degree (jacobianBracket P Q) + xyExp 1 1 = u + v := by
  sorry

/-- Exact change in the minimal total degree at the degree of the first polynomial. -/
theorem degree_at_first_degree (P Q : Plane K) (h : jacobianBracket P Q ≠ 0) :
    minDegree P Q P.totalDegree + P.totalDegree =
      minDegree P Q (P.totalDegree - 1) + (jacobianBracket P Q).totalDegree + 2 := by
  sorry

/-- The unmarked value set for a single order detects the Keller condition. -/
theorem keller_iff_unitShift (o : MonomialOrder (Fin 2)) (P Q : Plane K) :
    IsPlanarKellerPair P Q ↔ UnitShift (values o P Q) := by
  sorry

/-- The plane conjecture is equivalent to a realization problem for initial semigroups. -/
theorem plane_iff_realization (o : MonomialOrder (Fin 2)) :
    (∀ P Q : Plane K, IsPlanarKellerPair P Q → Function.Surjective (sub P Q)) ↔
    (∀ P Q : Plane K, UnitShift (values o P Q) → values o P Q = Set.univ) := by
  sorry

end TruthMines.PlaneValueSemigroup
