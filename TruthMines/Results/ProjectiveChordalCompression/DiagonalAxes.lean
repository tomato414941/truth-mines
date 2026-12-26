module

public import TruthMines.Results.ProjectiveChordalCompression.MatrixSecants
import Mathlib.Tactic

/-! Trace and two-block diagonal axes with their actual Frobenius inner products. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression
open scoped BigOperators InnerProductSpace Matrix

def diagonalAxis {k : ℕ} (a : Fin k → ℝ) : symmetricFrobenius k :=
  symmetricAxis (Matrix.diagonal a) (Matrix.isHermitian_diagonal _)

theorem diag_inner {k : ℕ} (a b : Fin k → ℝ) :
    ⟪diagonalAxis a,diagonalAxis b⟫_ℝ = ∑ i, a i*b i := by
  classical
  change ⟪WithLp.toLp 2 (fun ij : Fin k × Fin k => Matrix.diagonal a ij.1 ij.2),
    WithLp.toLp 2 (fun ij : Fin k × Fin k => Matrix.diagonal b ij.1 ij.2)⟫_ℝ = _
  simp [PiLp.inner_apply,RCLike.inner_apply,Fintype.sum_prod_type,Matrix.diagonal_apply,mul_comm]

theorem diag_projector {k : ℕ} (a : Fin k → ℝ) (u : UnitVector k) :
    ⟪diagonalAxis a,symLine (lineOf u)⟫_ℝ = ∑ i, a i * (u : Coord k) i ^ 2 := by
  rw [diagonalAxis,axis_projector_inner]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,matrixVector,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem unit_coordinate_sq {k : ℕ} (u : UnitVector k) :
    (∑ i, ((u : Coord k) i)^2) = 1 := by
  have h := real_inner_self_eq_norm_sq (u : Coord k)
  rw [unitVector_norm] at h
  simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,pow_two,one_mul] using h

theorem trace_axis_vanishes {k : ℕ} (u v : UnitVector k) :
    ⟪diagonalAxis (fun _ => 1), symLine (lineOf u) - symLine (lineOf v)⟫_ℝ = 0 := by
  simp only [inner_sub_right,diag_projector,one_mul,unit_coordinate_sq,sub_self]

def blockWeights {k p q : ℕ} (e : Fin k ≃ Fin p ⊕ Fin q) (a b : ℝ) (i : Fin k) : ℝ :=
  Sum.elim (fun _ => a) (fun _ => b) (e i)

theorem sum_block {k p q : ℕ} (e : Fin k ≃ Fin p ⊕ Fin q) (a b : ℝ) :
    ∑ i, blockWeights e a b i = p*a + q*b := by
  change (∑ i, (Sum.elim (fun _ : Fin p => a) (fun _ : Fin q => b)) (e i)) = _
  rw [e.sum_comp]
  simp [Fintype.sum_sum_type]

theorem block_diag_inner {k p q : ℕ} (e : Fin k ≃ Fin p ⊕ Fin q) (a b c d : ℝ) :
    ⟪diagonalAxis (blockWeights e a b),diagonalAxis (blockWeights e c d)⟫_ℝ =
      p*(a*c)+q*(b*d) := by
  rw [diag_inner,← sum_block e]
  apply Finset.sum_congr rfl
  intro i _
  unfold blockWeights
  cases e i <;> rfl

end TruthMines.Results.ProjectiveChordalCompression
