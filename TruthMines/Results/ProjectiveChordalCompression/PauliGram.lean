module

public import TruthMines.Results.ProjectiveChordalCompression.PauliPencil
public import TruthMines.Results.ProjectiveChordalCompression.DiagonalAxes
import Mathlib.Tactic

/-! The pencil is Frobenius-orthogonal to the trace, with Gram form
(2p(ac+bd)), including when the unused block is nonempty. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression.Pauli
open scoped BigOperators InnerProductSpace

private theorem row_gram {p r : ℕ} (a b c d : ℝ) (i : Index p r) :
    ∑ j, entry a b i j * entry c d i j =
      match i with
      | .inl _ => a*c+b*d
      | .inr (.inl _) => a*c+b*d
      | .inr (.inr _) => 0 := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases i with t|t|t <;>
    simp [entry,ite_mul,mul_ite,add_comm]

theorem axis_gram {k p r : ℕ} (e : Fin k ≃ Index p r) (a b c d : ℝ) :
    ⟪axis e a b,axis e c d⟫_ℝ = 2*(p:ℝ)*(a*c+b*d) := by
  classical
  change ⟪WithLp.toLp 2 (fun ij : Fin k × Fin k => pencil e a b ij.1 ij.2),
    WithLp.toLp 2 (fun ij : Fin k × Fin k => pencil e c d ij.1 ij.2)⟫_ℝ = _
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_prod_type]
  change (∑ i, ∑ j, entry c d (e i) (e j) * entry a b (e i) (e j)) = _
  have hrow (i : Fin k) : (∑ j, entry c d (e i) (e j) * entry a b (e i) (e j)) =
      ∑ j, entry c d (e i) j * entry a b (e i) j :=
    e.sum_comp (fun j => entry c d (e i) j * entry a b (e i) j)
  simp_rw [hrow,row_gram]
  rw [← e.symm.sum_comp]
  simp [Fintype.sum_sum_type]
  ring

theorem trace_orthogonal {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) :
    ⟪diagonalAxis (fun _ => 1),axis e a b⟫_ℝ = 0 := by
  classical
  change ⟪WithLp.toLp 2 (fun ij : Fin k × Fin k => Matrix.diagonal (fun _ => (1:ℝ)) ij.1 ij.2),
    WithLp.toLp 2 (fun ij : Fin k × Fin k => pencil e a b ij.1 ij.2)⟫_ℝ = 0
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_prod_type,Matrix.diagonal_apply]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change (∑ i, entry a b (e i) (e i)) = 0
  rw [← e.symm.sum_comp]
  simp [Fintype.sum_sum_type,entry]

end TruthMines.Results.ProjectiveChordalCompression.Pauli
