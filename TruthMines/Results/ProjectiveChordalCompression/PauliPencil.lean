module

public import TruthMines.Results.ProjectiveChordalCompression.MatrixSecants
import Mathlib.Tactic

/-! The two real Pauli blocks, pulled back from orthonormal coordinates.
On the active planes each linear combination squares to a scalar; the unused
odd coordinate is killed, rather than being counted as a second copy. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression
namespace Pauli
open scoped BigOperators InnerProductSpace Matrix

abbrev Index (p r : ℕ) := Fin p ⊕ (Fin p ⊕ Fin r)

def entry {p r : ℕ} (a b : ℝ) : Index p r → Index p r → ℝ
  | .inl i, .inl j => if i=j then a else 0
  | .inl i, .inr (.inl j) => if i=j then b else 0
  | .inr (.inl i), .inl j => if i=j then b else 0
  | .inr (.inl i), .inr (.inl j) => if i=j then -a else 0
  | _, _ => 0

theorem symmetric_entry {p r : ℕ} (a b : ℝ) (i j : Index p r) : entry a b i j = entry a b j i := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp [entry,eq_comm]

def pencil {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) : Square k :=
  Matrix.of (fun i j => entry a b (e i) (e j))

theorem pencil_hermitian {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) :
    (pencil e a b).IsHermitian :=
  Matrix.IsHermitian.ext (fun i j => symmetric_entry a b (e j) (e i))

def axis {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) : symmetricFrobenius k :=
  symmetricAxis (pencil e a b) (pencil_hermitian e a b)

private theorem sum_index {k p r : ℕ} (e : Fin k ≃ Index p r) {M : Type*} [AddCommMonoid M]
    (f : Fin k → M) : ∑ i, f i = (∑ i : Fin p, f (e.symm (.inl i))) +
      (∑ j : Fin p, f (e.symm (.inr (.inl j)))) + (∑ t : Fin r, f (e.symm (.inr (.inr t)))) := by
  rw [← e.symm.sum_comp f, Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]

private theorem index_action {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) (x : Coord k) (i : Index p r) :
    matrixVector (pencil e a b) x (e.symm i) = match i with
      | .inl t => a*x (e.symm (.inl t))+b*x (e.symm (.inr (.inl t)))
      | .inr (.inl t) => b*x (e.symm (.inl t))-a*x (e.symm (.inr (.inl t)))
      | .inr (.inr _) => 0 := by
  change ∑ j, entry a b (e (e.symm i)) (e j) * x j = _
  rw [e.apply_symm_apply,sum_index e]
  rcases i with t|t|t <;>
    simp [entry,ite_mul,sub_eq_add_neg,neg_mul]

theorem pencil_contraction {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) (x : Coord k) :
    ‖matrixVector (pencil e a b) x‖^2 ≤ (a^2+b^2)*‖x‖^2 := by
  have norm_sq (z : Coord k) : ‖z‖^2 = ∑ i, (z i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,pow_two]
  rw [norm_sq,norm_sq,sum_index e,sum_index e]
  simp only [index_action,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
  have hh : (∑ i : Fin p, (a*x (e.symm (.inl i))+b*x (e.symm (.inr (.inl i))))^2) +
      (∑ i : Fin p, (b*x (e.symm (.inl i))-a*x (e.symm (.inr (.inl i))))^2) =
      (a^2+b^2)*((∑ i : Fin p, (x (e.symm (.inl i)))^2) +
                  (∑ i : Fin p, (x (e.symm (.inr (.inl i))))^2)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh,mul_add]
  have hw : 0 ≤ (a^2+b^2)*(∑ t : Fin r, (x (e.symm (.inr (.inr t))))^2) := by positivity
  linarith

theorem axis_linear {k p r : ℕ} (e : Fin k ≃ Index p r) (a b : ℝ) :
    axis e a b = a • axis e 1 0 + b • axis e 0 1 := by
  ext ⟨i,j⟩
  change entry a b (e i) (e j) = a*entry 1 0 (e i) (e j) + b*entry 0 1 (e i) (e j)
  rcases e i with i|i|i <;> rcases e j with j|j|j <;>
    simp [entry]

theorem simultaneous_secants {k p r : ℕ} (e : Fin k ≃ Index p r) (u v : UnitVector k) :
    ⟪axis e 1 0,symLine (lineOf u)-symLine (lineOf v)⟫_ℝ^2 +
      ⟪axis e 0 1,symLine (lineOf u)-symLine (lineOf v)⟫_ℝ^2 ≤ 2*dist (lineOf u) (lineOf v)^2 := by
  let x := symLine (lineOf u)-symLine (lineOf v)
  let a := ⟪axis e 1 0,x⟫_ℝ
  let b := ⟪axis e 0 1,x⟫_ℝ
  have h := matrix_secant_estimate _ (pencil_hermitian e a b) u v _ (pencil_contraction e a b)
  change ⟪axis e a b,x⟫_ℝ^2 ≤ _ at h
  rw [axis_linear,inner_add_left,real_inner_smul_left (axis e 1 0) x a,
    real_inner_smul_left (axis e 0 1) x b] at h
  change (a*a+b*b)^2 ≤ 2*(a^2+b^2)*dist (lineOf u) (lineOf v)^2 at h
  change a^2+b^2 ≤ _
  by_cases hz : a^2+b^2=0
  · rw [hz]; positivity
  · have hp : 0<a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    apply le_of_mul_le_mul_left (a := a^2+b^2) _ hp
    nlinarith only [h]

end Pauli
end TruthMines.Results.ProjectiveChordalCompression
