module

public import TruthMines.Results.ProjectiveChordalCompression.SymmetricParameter
public import TruthMines.Results.ProjectiveChordalCompression.CollidingEnsembles
import Mathlib.Tactic

/-! The Frobenius Euclidean space of symmetric arrays and its exact dimension.
The rank-one inputs lie in the trace-one affine hyperplane of this space. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

def symmetricFrobenius (k : ℕ) : Submodule ℝ (Frobenius k) where
  carrier := {A | ∀ i j : Fin k, A (i,j) = A (j,i)}
  add_mem' := by intro a b ha hb i j; change a (i,j) + b (i,j) = a (j,i) + b (j,i);rw [ha i j,hb i j]
  zero_mem' := by intro i j; rfl
  smul_mem' := by intro c a ha i j; change c * a (i,j) = c * a (j,i);rw [ha i j]

noncomputable def symmetricCoordinateEquiv (k : ℕ) :
    (SymIndex k → ℝ) ≃ₗ[ℝ] symmetricFrobenius k where
  toFun x := ⟨WithLp.toLp 2 (fun ij => x s(ij.1,ij.2)),fun i j => congrArg x Sym2.eq_swap⟩
  invFun A := Sym2.lift ⟨fun i j => (A : Frobenius k) (i,j),A.property⟩
  left_inv x := by funext s; induction s using Sym2.ind with | _ i j => rfl
  right_inv x := by ext ⟨i,j⟩; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

theorem symmetricFrobenius_finrank (k : ℕ) :
    Module.finrank ℝ (symmetricFrobenius k) = k*(k+1)/2 := by
  rw [← (symmetricCoordinateEquiv k).finrank_eq,Module.finrank_fintype_fun_eq_card,card_symIndex]

def symLine {k : ℕ} (x : Lines k) : symmetricFrobenius k :=
  ⟨x,by
    obtain ⟨u,hu⟩ := x.property
    intro i j
    rw [← hu]
    exact mul_comm _ _⟩

@[simp] theorem symLine_dist {k : ℕ} (x y : Lines k) : dist (symLine x) (symLine y) = dist x y := rfl

end TruthMines.Results.ProjectiveChordalCompression
