import TruthMines.JacobianConjecture.Defs
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The initial semigroup of a plane polynomial pair

The value set remembers just the leading exponent of each nonzero element of the
subalgebra. Neither input generator is marked. Coordinates of exponents are indexed by
`Fin 2`. The order used for leading terms can be any monomial order, whereas the
maximum of a finite set of offsets is for the coordinatewise partial order.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture
open scoped MonomialOrder Polynomial

abbrev Exp := Fin 2 →₀ ℕ
abbrev Plane (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev Expr (K : Type*) [Field K] := Polynomial (Polynomial K)

variable {K : Type*} [Field K]

/-- Evaluate the coefficient variable at `P` and the outer variable at `Q`. -/
def sub (P Q : Plane K) : Expr K →+* Plane K :=
  Polynomial.eval₂RingHom (Polynomial.aeval P).toRingHom Q

/-- Leading exponents of all nonzero polynomials in the image subalgebra. -/
def values (o : MonomialOrder (Fin 2)) (P Q : Plane K) : Set Exp :=
  {e | ∃ H : Expr K, sub P Q H ≠ 0 ∧ o.degree (sub P Q H) = e}

/-- A disjoint union of translates of a free two-generator monoid, with a greatest
offset. This definition involves only the subset of the exponent lattice. -/
structure Frame (S : Set Exp) (u v : Exp) (B : Finset Exp) (M : Exp) : Prop where
  transverse : u 0 * v 1 ≠ u 1 * v 0
  greatest : IsGreatest (B : Set Exp) M
  cover : ∀ z, z ∈ S ↔ ∃ b ∈ B, ∃ i j : ℕ, z = b + i • u + j • v
  unique : ∀ b ∈ B, ∀ c ∈ B, ∀ i j k l : ℕ,
    b + i • u + j • v = c + k • u + l • v → b = c ∧ i = k ∧ j = l

/-- A test on an unmarked set of exponents, with no derivatives or coefficients. -/
def UnitShift (S : Set Exp) : Prop :=
  ∃ u v B M, Frame S u v B M ∧ M + xyExp 1 1 = u + v

/-- Minimum total degree over expressions of prescribed outer degree with nonzero output. -/
def minDegree (P Q : Plane K) (j : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ H : Expr K, H.natDegree = j ∧ sub P Q H ≠ 0 ∧
    (sub P Q H).totalDegree = d}

end TruthMines.PlaneValueSemigroup
