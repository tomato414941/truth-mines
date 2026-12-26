module

public import TruthMines.Results.ProjectiveChordalCompression.DiagonalAxes
public import TruthMines.Results.ProjectiveChordalCompression.UnnormalizedAxes
import Mathlib.Tactic

/-! Orthogonal projection discarding the trace and the balanced traceless
two-eigenvalue direction attains the first nonlinear upper bound. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression
open scoped BigOperators InnerProductSpace Matrix

private theorem sign_action {k p q : ℕ} (e : Fin k ≃ Fin p ⊕ Fin q) (x : Coord k) :
    ‖matrixVector (Matrix.diagonal (blockWeights e 1 (-1))) x‖^2 ≤ 1 * ‖x‖^2 := by
  rw [one_mul,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  apply le_of_eq
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,matrixVector,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  unfold blockWeights
  cases e i <;> simp

private theorem block_moment {k p q : ℕ} (e : Fin k ≃ Fin p ⊕ Fin q) (hk : p+q=k)
    (u : UnitVector k) :
    ⟪diagonalAxis (blockWeights e q (-(p:ℝ))),symLine (lineOf u)⟫_ℝ =
      (k:ℝ)/2*⟪diagonalAxis (blockWeights e 1 (-1)),symLine (lineOf u)⟫_ℝ +
        ((q:ℝ)-p)/2 := by
  have hkr : (p:ℝ)+q=k := by exact_mod_cast hk
  rw [diag_projector,diag_projector]
  have he (i : Fin k) : blockWeights e q (-(p:ℝ)) i =
      (k:ℝ)/2*blockWeights e 1 (-1) i + ((q:ℝ)-p)/2 := by
    unfold blockWeights
    cases e i <;> simp only [Sum.elim_inl,Sum.elim_inr,mul_one,mul_neg,mul_one] <;> linarith
  calc
    _ = (k:ℝ)/2*(∑ i, blockWeights e 1 (-1) i*(u : Coord k) i^2) +
        ((q:ℝ)-p)/2*(∑ i, (u : Coord k) i^2) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he]; ring
    _ = _ := by rw [unit_coordinate_sq u,mul_one]

theorem first_attainment {k : ℕ} (hk : 3 ≤ k) :
    ∃ f : Lines k → Coord (compressedDim k), (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x y, optimalSquaredFactor k*dist x y^2 ≤ dist (f x) (f y)^2 := by
  classical
  let p := k/2
  let q := (k+1)/2
  have hp : 0<p := by dsimp [p]; omega
  have hq : 0<q := by dsimp [q]; omega
  have hsum : p+q=k := by dsimp [p,q]; omega
  have hs : (p:ℝ)+q=k := by exact_mod_cast hsum
  let e : Fin k ≃ Fin p ⊕ Fin q := Fintype.equivOfCardEq (by simpa using hsum.symm)
  let I := diagonalAxis (blockWeights e 1 1)
  let H := diagonalAxis (blockWeights e q (-(p:ℝ)))
  let S := diagonalAxis (blockWeights e 1 (-1))
  let v : Bool → symmetricFrobenius k := fun b => if b then H else I
  have hone : blockWeights e 1 1 = (fun _ => 1) := by funext i; unfold blockWeights; cases e i <;> rfl
  have hii : ‖I‖^2 = (k:ℝ) := by
    rw [← real_inner_self_eq_norm_sq I]
    change ⟪diagonalAxis (blockWeights e 1 1),diagonalAxis (blockWeights e 1 1)⟫_ℝ = _
    rw [block_diag_inner]; simpa using hs
  have hhh : ‖H‖^2 = (k:ℝ)*p*q := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪diagonalAxis _,diagonalAxis _⟫_ℝ = _
    rw [block_diag_inner,← hs]; ring
  have hih : ⟪I,H⟫_ℝ = 0 := by
    change ⟪diagonalAxis _,diagonalAxis _⟫_ℝ = _
    rw [block_diag_inner]; ring
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    cases i with
    | false =>
      intro h; change I=0 at h
      rw [h,norm_zero,zero_pow (by decide)] at hii
      exact (show (0:ℝ)<k by positivity).ne hii
    | true =>
      intro h; change H=0 at h
      rw [h,norm_zero,zero_pow (by decide)] at hhh
      exact (show (0:ℝ)<(k:ℝ)*p*q by positivity).ne hhh
  apply attainment_of_axes v hv
  · intro i j hij
    cases i <;> cases j <;> simp_all [v,real_inner_comm H I]
  · simp [compressedDim]; have := Nat.mul_le_mul hk (show 4 ≤ k+1 by omega); omega
  · rintro ⟨_,u,rfl⟩ ⟨_,z,rfl⟩
    let t := symLine (lineOf u) - symLine (lineOf z)
    have htr : ⟪I,t⟫_ℝ = 0 := by simpa [I,hone,t] using trace_axis_vanishes u z
    have hh : ⟪H,t⟫_ℝ = ((k:ℝ)/2)*⟪S,t⟫_ℝ := by
      simp only [H,t,S,inner_sub_right,block_moment e hsum]
      ring
    have hd := matrix_secant_estimate (Matrix.diagonal (blockWeights e 1 (-1)))
      (Matrix.isHermitian_diagonal _) u z 1 (sign_action e)
    change ⟪S,t⟫_ℝ ^2 ≤ 2*1*dist (lineOf u) (lineOf z)^2 at hd
    change (∑ i, ⟪v i,t⟫_ℝ^2/‖v i‖^2) ≤ (1-optimalSquaredFactor k)*dist (lineOf u) (lineOf z)^2
    rw [Fintype.sum_bool]
    change ⟪H,t⟫_ℝ^2/‖H‖^2 + ⟪I,t⟫_ℝ^2/‖I‖^2 ≤ _
    rw [htr,zero_pow (by decide),zero_div,add_zero,hh,hhh]
    change _ ≤ (1-(1-(k:ℝ)/(2*(p:ℝ)*q)))*dist (lineOf u) (lineOf z)^2
    have hk' : (0:ℝ) < k := by positivity
    have hp' : (0:ℝ) < p := by positivity
    have hq' : (0:ℝ) < q := by positivity
    calc
      _ = ((k:ℝ)/(4*p*q))*⟪S,t⟫_ℝ^2 := by field_simp; ring
      _ ≤ ((k:ℝ)/(4*p*q))*(2*1*dist (lineOf u) (lineOf z)^2) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp; ring

end TruthMines.Results.ProjectiveChordalCompression
