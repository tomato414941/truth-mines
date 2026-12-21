import TruthMines.JacobianF11.Exclusion

set_option autoImplicit false

namespace TruthMines.JacobianF11

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K]

/-- No plane Keller pair has the F11 initial faces with even smaller multiplicity. -/
theorem exclude_even_F11 [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {m n : ℕ} (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    {θ a b : K} (hθ : θ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : Profile P m θ a) (hQ : Profile Q n θ b) :
    ¬ IsPlanarKellerPair P Q := by
  intro hj
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hP.reduce hQ ⟨hm, hn⟩ hθ ha hb hj
  exact h.impossible hm he

end TruthMines.JacobianF11
