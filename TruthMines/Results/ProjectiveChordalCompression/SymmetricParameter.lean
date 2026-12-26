module

public import TruthMines.Results.ProjectiveChordalCompression.JordanColumns
public import TruthMines.Results.ProjectiveChordalCompression.OddCoordinates
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-! The test parameter contains each unordered matrix entry exactly once.
Appending an extra odd statistic therefore costs exactly one target coordinate. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped MatrixOrder CStarAlgebra Matrix.Norms.L2Operator

abbrev SymIndex (k : ℕ) := Sym2 (Fin k)

def symmetricParameter {k : ℕ} (x : SymIndex k → ℝ) : Square k :=
  Matrix.of (fun i j => x s(i,j))

theorem symmetricParameter_continuous {k : ℕ} : Continuous (@symmetricParameter k) :=
  continuous_pi (fun i => continuous_pi (fun j => continuous_apply s(i,j)))

theorem symmetricParameter_selfAdjoint {k : ℕ} (x : SymIndex k → ℝ) :
    IsSelfAdjoint (symmetricParameter x) :=
  Matrix.IsHermitian.ext fun i j => by
    change x s(j,i) = x s(i,j)
    rw [Sym2.eq_swap (a := j) (b := i)]

theorem symmetricParameter_ne_zero {k : ℕ} {x : SymIndex k → ℝ} (hx : x ≠ 0) :
    symmetricParameter x ≠ 0 := by
  intro h
  apply hx
  funext s
  induction s using Sym2.ind with
  | _ i j => exact congrFun (congrFun h i) j

theorem card_symIndex (k : ℕ) : Fintype.card (SymIndex k) = k*(k+1)/2 := by
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right]
  congr 1
  simp [Nat.mul_comm]

/-- An arbitrary continuous odd test on the real symmetric matrices vanishes
at a nonzero symmetric matrix when its coordinate count is one less. -/
theorem symmetric_odd_zero {k : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (hc : k*(k+1)/2 = Fintype.card J + 1)
    (F : Square k → J → ℝ) (hf : Continuous (fun x => F (symmetricParameter x)))
    (ho : ∀ A, IsSelfAdjoint A → F (-A) = -F A) :
    ∃ A : Square k, A ≠ 0 ∧ IsSelfAdjoint A ∧ F A = 0 := by
  obtain ⟨x,hx,h⟩ := Antipodal.coordinate_odd_zero ((card_symIndex k).trans hc)
    (fun x => F (symmetricParameter x)) hf
    (fun x => ho _ (symmetricParameter_selfAdjoint x))
  exact ⟨_,symmetricParameter_ne_zero hx,symmetricParameter_selfAdjoint _,h⟩

end TruthMines.Results.ProjectiveChordalCompression
