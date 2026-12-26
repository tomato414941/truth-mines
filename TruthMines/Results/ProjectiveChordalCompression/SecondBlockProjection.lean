module

public import TruthMines.Results.ProjectiveChordalCompression.PauliGram
public import TruthMines.Results.ProjectiveChordalCompression.UnnormalizedAxes
import Mathlib.Tactic

/-! The orthogonal complement of the trace and two real Clifford axes realizes
the optimum in codimension two, including the odd-dimensional leftover axis. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace
open Pauli

theorem second_attainment {k : ℕ} (hk : 3 ≤ k) :
    ∃ f : Lines k → Coord (compressedDim k - 1), (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x y, secondSquaredFactor k*dist x y^2 ≤ dist (f x) (f y)^2 := by
  classical
  let p := k/2
  let r := k%2
  have hp : 0<p := by dsimp [p]; omega
  have hr : p+(p+r)=k := by dsimp [p,r]; omega
  let e : Fin k ≃ Index p r := Fintype.equivOfCardEq (by simpa [Index] using hr.symm)
  let I := @diagonalAxis k (fun _ => 1)
  let Z := axis e 1 0
  let X := axis e 0 1
  let v : Fin 3 → symmetricFrobenius k := ![I,Z,X]
  have hI : ‖I‖^2 = k := by
    rw [← real_inner_self_eq_norm_sq I]
    change ⟪diagonalAxis (fun _ : Fin k => 1),diagonalAxis (fun _ => 1)⟫_ℝ = _
    rw [diag_inner]; simp
  have hZ : ‖Z‖^2 = 2*(p:ℝ) := by rw [← real_inner_self_eq_norm_sq Z]; change ⟪axis e 1 0, axis e 1 0⟫_ℝ = _; rw [axis_gram]; ring
  have hX : ‖X‖^2 = 2*(p:ℝ) := by rw [← real_inner_self_eq_norm_sq X]; change ⟪axis e 0 1, axis e 0 1⟫_ℝ = _; rw [axis_gram]; ring
  have hnI : I ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hI; exact (show (0:ℝ)<k by positivity).ne hI
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hnZ : Z ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hZ; linarith
  have hnX : X ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hX; linarith
  have hIZ : ⟪I,Z⟫_ℝ=0 := trace_orthogonal e 1 0
  have hIX : ⟪I,X⟫_ℝ=0 := trace_orthogonal e 0 1
  have hZX : ⟪Z,X⟫_ℝ=0 := by change ⟪axis e 1 0, axis e 0 1⟫_ℝ = _; rw [axis_gram]; ring
  have hZI : ⟪Z,I⟫_ℝ=0 := (real_inner_comm I Z).trans hIZ
  have hXI : ⟪X,I⟫_ℝ=0 := (real_inner_comm I X).trans hIX
  have hXZ : ⟪X,Z⟫_ℝ=0 := (real_inner_comm Z X).trans hZX
  apply attainment_of_axes v
  · intro i; fin_cases i <;> assumption
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | assumption
  · simp [compressedDim]; have := Nat.mul_le_mul hk (show 4 ≤ k+1 by omega); omega
  · rintro ⟨_,u,rfl⟩ ⟨_,z,rfl⟩
    let t := symLine (lineOf u) - symLine (lineOf z)
    have hz : ⟪I,t⟫_ℝ=0 := trace_axis_vanishes u z
    have h := simultaneous_secants e u z
    change ⟪Z,t⟫_ℝ^2+⟪X,t⟫_ℝ^2 ≤ 2*dist (lineOf u) (lineOf z)^2 at h
    change (∑ i : Fin 3, ⟪v i,t⟫_ℝ^2/‖v i‖^2) ≤
      (1-(1-1/(p:ℝ)))*dist (lineOf u) (lineOf z)^2
    rw [Fin.sum_univ_three]
    change ⟪I,t⟫_ℝ^2/‖I‖^2 + ⟪Z,t⟫_ℝ^2/‖Z‖^2 + ⟪X,t⟫_ℝ^2/‖X‖^2 ≤ _
    rw [hz,zero_pow (by decide),zero_div,zero_add,hZ,hX,← add_div]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith

end TruthMines.Results.ProjectiveChordalCompression
