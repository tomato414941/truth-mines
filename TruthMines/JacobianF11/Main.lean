import TruthMines.JacobianConjecture.Defs

/-!
# The even members of the plane Jacobian family F11

The chain in Guccione, Guccione, Horruitiner and Valqui, arXiv:1708.07936,
§5, row F11, starts at (7,21), runs to (1,0) and ends at (13/7,3).
We specify the initial face in the original polynomial coordinates.
-/

set_option autoImplicit false

namespace TruthMines.JacobianF11

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K]

/-- The basic form of weight seven for weights (7,-2). -/
noncomputable def edge (θ : K) : MvPolynomial (Fin 2) K :=
  X 0 * (X 0 ^ 2 * X 1 ^ 7 - C θ) ^ 3

/-- Rectangle and the complete first face of a component of multiplicity `r`.
All coefficients strictly below that face in this region are unrestricted. -/
def Profile (P : MvPolynomial (Fin 2) K) (r : ℕ) (θ c : K) : Prop :=
  (∀ d ∈ P.support, d 0 ≤ 7 * r ∧ d 1 ≤ 21 * r ∧ 7 * d 0 ≤ 7 * r + 2 * d 1) ∧
  ∀ d : Fin 2 →₀ ℕ, 7 * d 0 = 7 * r + 2 * d 1 →
    P.coeff d = (C c * edge θ ^ r).coeff d

/-- No plane Keller pair has the F11 initial faces with even smaller multiplicity. -/
theorem exclude_even_F11 [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {m n : ℕ} (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    {θ a b : K} (hθ : θ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : Profile P m θ a) (hQ : Profile Q n θ b) :
    ¬ IsPlanarKellerPair P Q := by
  sorry

end TruthMines.JacobianF11
