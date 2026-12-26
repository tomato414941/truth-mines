module

public import TruthMines.Results.ProjectiveChordalCompression.SymmetricFrobenius
import Mathlib.Tactic

/-! Polarization of a projector secant. One quadratic-form difference is
controlled by the product of the norms of the sum and difference of the marked
unit representatives. The square of that product is twice the squared chordal distance. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace Matrix

def matrixVector {k : ℕ} (A : Square k) (v : Coord k) : Coord k :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

def symmetricAxis {k : ℕ} (A : Square k) (hA : A.IsHermitian) : symmetricFrobenius k :=
  ⟨WithLp.toLp 2 (fun ij => A ij.1 ij.2), fun i j => (hA.apply i j).symm⟩

theorem axis_projector_inner {k : ℕ} (A : Square k) (hA : A.IsHermitian) (u : UnitVector k) :
    ⟪symmetricAxis A hA,symLine (lineOf u)⟫_ℝ = ⟪(u : Coord k),matrixVector A u⟫_ℝ := by
  classical
  change ⟪WithLp.toLp 2 (fun ij : Fin k × Fin k => A ij.1 ij.2),projector u⟫_ℝ = _
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,projector,matrixVector,
    Fintype.sum_prod_type,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem symmetric_matrix_inner {k : ℕ} (A : Square k) (hA : A.IsHermitian)
    (u v : Coord k) :
    ⟪u,matrixVector A v⟫_ℝ = ⟪matrixVector A u,v⟫_ℝ := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,matrixVector,Matrix.mulVec,
    dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hh := hA.apply i j
  simp only [star_trivial] at hh
  rw [hh]
  ring

theorem matrixVector_add {k : ℕ} (A : Square k) (u v : Coord k) :
    matrixVector A (u+v) = matrixVector A u + matrixVector A v := by
  change WithLp.toLp 2 (A *ᵥ (WithLp.ofLp u + WithLp.ofLp v)) = _
  rw [Matrix.mulVec_add]
  rfl

theorem axis_secant_polarization {k : ℕ} (A : Square k) (hA : A.IsHermitian)
    (u v : UnitVector k) :
    ⟪symmetricAxis A hA,symLine (lineOf u) - symLine (lineOf v)⟫_ℝ =
      ⟪(u : Coord k) - v,matrixVector A ((u : Coord k) + v)⟫_ℝ := by
  simp only [inner_sub_right,axis_projector_inner,matrixVector_add,inner_sub_left,inner_add_right]
  have he := symmetric_matrix_inner A hA (u : Coord k) v
  linarith [real_inner_comm (matrixVector A (u : Coord k)) (v : Coord k)]

theorem secant_norm_product {k : ℕ} (u v : UnitVector k) :
    ‖(u : Coord k) - v‖^2 * ‖(u : Coord k) + v‖^2 =
      2 * dist (lineOf u) (lineOf v)^2 := by
  change _ = 2*dist (projector u) (projector v)^2
  rw [norm_sub_sq_real,norm_add_sq_real,unitVector_norm,unitVector_norm,projector_dist_sq]
  ring

theorem matrix_secant_estimate {k : ℕ} (A : Square k) (hA : A.IsHermitian)
    (u v : UnitVector k) (t : ℝ) (hop : ∀ x, ‖matrixVector A x‖^2 ≤ t*‖x‖^2) :
    ⟪symmetricAxis A hA,symLine (lineOf u) - symLine (lineOf v)⟫_ℝ^2 ≤
      2*t*dist (lineOf u) (lineOf v)^2 := by
  rw [axis_secant_polarization]
  let x : Coord k := (u : Coord k) - v
  let y : Coord k := (u : Coord k) + v
  have hc := abs_real_inner_le_norm x (matrixVector A y)
  have hc2 := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hc
  rw [sq_abs,mul_pow] at hc2
  have ht := mul_le_mul_of_nonneg_left (hop y) (sq_nonneg ‖x‖)
  have he : ‖x‖^2*‖y‖^2 = 2*dist (lineOf u) (lineOf v)^2 := secant_norm_product u v
  change ⟪x,matrixVector A y⟫_ℝ^2 ≤ _
  calc
    _ ≤ ‖x‖^2*(t*‖y‖^2) := hc2.trans ht
    _ = 2*t*dist (lineOf u) (lineOf v)^2 := by rw [mul_left_comm,he]; ring

end TruthMines.Results.ProjectiveChordalCompression
