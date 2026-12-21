import TruthMines.JacobianConjecture.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Total degrees of plane Keller pairs

The first target concerns arbitrary coprime reduced degrees. The other two
targets are consequences for the spacing and number of actual degrees.
-/

set_option autoImplicit false

namespace TruthMines.JacobianDegreeSparsity

open MvPolynomial JacobianConjecture

universe u

variable {K : Type u} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

/-- A terminal edge provides a divisor with numerator bounded by the input gcd. -/
theorem terminal_divisor {g m n : ℕ} (hg : 0 < g) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hc : m.Coprime n) (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*n)
    (h : IsPlanarKellerPair P Q) :
    ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
      (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) := by
  sorry

/-- In the indicated interval the degree difference must divide both degrees. -/
theorem small_gap_dvd {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (hp : P.totalDegree = a) (hq : Q.totalDegree = a+t)
    (h : IsPlanarKellerPair P Q) (hgap : t^2 < a+(a+t)) :
    t ∣ a := by
  sorry

/-- For every maximum degree N a single set of size O_ε(N^(1/2+ε))
covers the possible smaller degrees in every characteristic-zero field. -/
theorem keller_degree_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ)/2 + ε) ∧
      ∀ {L : Type u} [Field L] [CharZero L] {F G : MvPolynomial (Fin 2) L},
        IsPlanarKellerPair F G → F.totalDegree ≤ N → G.totalDegree = N →
          F.totalDegree ∈ S := by
  sorry

end TruthMines.JacobianDegreeSparsity
