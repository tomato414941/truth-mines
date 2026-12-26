module

public import TruthMines.Results.ProjectiveChordalCompression.SymmetricFrobenius
import Mathlib.Tactic

/-! Discard an orthonormal family in the genuine symmetric Frobenius space and
identify its orthogonal complement isometrically with the standard Euclidean target. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace
open Submodule Module

private theorem projected_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (v : ι → E) (hv : Orthonormal ℝ v)
    (x : E) :
    ‖(span ℝ (Set.range v)).orthogonalProjectionOnto x‖^2 = ∑ j, ⟪v j,x⟫_ℝ^2 := by
  classical
  let S := span ℝ (Set.range v)
  let b : Basis ι ℝ S := Basis.span hv.linearIndependent
  have hb : Orthonormal ℝ b := by
    convert orthonormal_span hv using 1
    funext i
    exact Basis.span_apply _ _
  let B := b.toOrthonormalBasis hb
  have hB (i : ι) : (B i : E) = v i := by
    change ((b.toOrthonormalBasis hb i : S) : E) = v i
    simp only [Basis.coe_toOrthonormalBasis]
    exact congrArg (fun w : S => (w : E)) (Basis.span_apply hv.linearIndependent i)
  change ‖S.orthogonalProjectionOnto x‖^2 = _
  rw [← B.sum_sq_inner_right]
  simp only [inner_orthogonalProjectionOnto_eq_of_mem_left,hB]

/-- A quantitative bound on the discarded coefficients yields an attaining
map into the *specified* target dimension rather than an ambient residual. -/
theorem attainment_of_frame {k m : ℕ} {ι : Type*} [Fintype ι] {c : ℝ}
    (v : ι → symmetricFrobenius k) (hv : Orthonormal ℝ v)
    (hdim : m + Fintype.card ι = k*(k+1)/2)
    (hsec : ∀ x y : Lines k, (∑ j, ⟪v j, symLine x - symLine y⟫_ℝ^2) ≤
      (1-c)*dist x y^2) :
    ∃ f : Lines k → Coord m, (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x y, c*dist x y^2 ≤ dist (f x) (f y)^2 := by
  classical
  let S : Submodule ℝ (symmetricFrobenius k) := span ℝ (Set.range v)
  have hS : finrank ℝ S = Fintype.card ι := finrank_span_eq_card hv.linearIndependent
  have hK : finrank ℝ Sᗮ = m := by
    have h := S.finrank_add_finrank_orthogonal
    rw [hS,symmetricFrobenius_finrank] at h
    omega
  let e := ((stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hK)).repr
  let f := fun x : Lines k => e (Sᗮ.orthogonalProjectionOnto (symLine x))
  have he (x y : Lines k) : dist (f x) (f y) = ‖Sᗮ.orthogonalProjectionOnto (symLine x - symLine y)‖ := by
    change dist (e _) (e _) = _
    rw [e.dist_map,dist_eq_norm,map_sub]
    rfl
  have hdr (x y : Lines k) : ‖symLine x - symLine y‖ = dist x y :=
    (dist_eq_norm (symLine x) (symLine y)).symm
  refine ⟨f,?_,?_⟩
  · intro x y
    rw [he,← hdr]
    exact Sᗮ.norm_orthogonalProjectionOnto_apply_le _
  · intro x y
    have hp := norm_sq_eq_add_norm_sq_projection (symLine x - symLine y) S
    have hproj := projected_sq v hv (symLine x - symLine y)
    rw [hdr] at hp
    change ‖S.orthogonalProjectionOnto (symLine x - symLine y)‖^2 = _ at hproj
    have h := hsec x y
    rw [he]
    nlinarith

end TruthMines.Results.ProjectiveChordalCompression
