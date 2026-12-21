import TruthMines.JacobianConjecture.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# No proper rational intermediate field over one Keller coordinate
-/

set_option autoImplicit false

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

variable {K : Type*} [Field K]

/-- The function field of the source plane. -/
abbrev Plane (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 2) K)

/-- Regard a polynomial as a rational function on the source. -/
noncomputable abbrev inc : MvPolynomial (Fin 2) K →+* Plane K := algebraMap _ _

/-- If K(P,H) contains Q, it equals K(P,Q). In particular no proper
intermediate extension of K(P,Q) in K(x,y) is rational over K(P). -/
theorem no_rational_intermediate [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) (H : Plane K)
    (hq : inc Q ∈ IntermediateField.adjoin K ({inc P, H} : Set (Plane K))) :
    H ∈ IntermediateField.adjoin K ({inc P, inc Q} : Set (Plane K)) := by
  sorry

end TruthMines.JacobianIntermediate
