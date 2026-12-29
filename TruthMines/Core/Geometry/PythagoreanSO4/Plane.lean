module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate plane rotations in four dimensions

The usual real 4-by-4 Givens rotations, with their exact multiplication,
inverse and determinant, acting on the actual matrix special orthogonal
group. They will be used for the classical rotation generation theorem.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.Geometry.PythagoreanSO4

/-- The identity matrix outside the ordered coordinate plane `(i,j)`,
and the rotation block `[[c,-s],[s,c]]` in that plane. -/
def planeRotation (i j : Fin 4) (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r k ↦
    if r = i then
      if k = i then c else if k = j then -s else 0
    else if r = j then
      if k = i then s else if k = j then c else 0
    else if r = k then 1 else 0

/-- Left multiplication by a plane rotation is exactly the two-row
Givens operation. -/
theorem planeRotation_mul_apply {i j : Fin 4} (h : i ≠ j) (c s : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r k : Fin 4) :
    (planeRotation i j c s * M) r k =
      if r = i then c * M i k - s * M j k
      else if r = j then s * M i k + c * M j k else M r k := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : r = i
  · subst r
    have he : (∑ l, planeRotation i j c s i l * M l k) =
        (∑ l : Fin 4, if l = i then c * M i k else 0) +
        (∑ l : Fin 4, if l = j then -s * M j k else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hli : l = i
      · subst l
        simp [planeRotation, h]
      · by_cases hlj : l = j
        · subst l
          simp [planeRotation, h.symm]
        · simp [planeRotation, hli, hlj]
    rw [he]
    simp; ring
  · by_cases hj : r = j
    · subst r
      have he : (∑ l, planeRotation i j c s j l * M l k) =
          (∑ l : Fin 4, if l = i then s * M i k else 0) +
          (∑ l : Fin 4, if l = j then c * M j k else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hli : l = i
        · subst l
          simp [planeRotation, h, h.symm]
        · by_cases hlj : l = j
          · subst l
            simp [planeRotation, h.symm]
          · simp [planeRotation, h.symm, hli, hlj]
      rw [he]
      simp [h.symm]
    · have he : (∑ l, planeRotation i j c s r l * M l k) =
          ∑ l : Fin 4, if l = r then M r k else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l = r
        · subst l
          simp [planeRotation, hi, hj]
        · simp [planeRotation, hi, hj, hl, Ne.symm hl]
      rw [he]
      simp [hi, hj]

theorem planeRotation_one_zero {i j : Fin 4} (h : i ≠ j) :
    planeRotation i j 1 0 = 1 := by
  ext r k
  by_cases hi : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation]
    · simp [planeRotation, hk, Ne.symm hk]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = j
      · subst k
        simp [planeRotation, h.symm]
      · simp [planeRotation, h.symm, hk, Ne.symm hk]
    · simp [planeRotation, Matrix.one_apply, hi, hj]

theorem planeRotation_mul {i j : Fin 4} (h : i ≠ j) (c s d t : ℝ) :
    planeRotation i j c s * planeRotation i j d t =
      planeRotation i j (c*d-s*t) (s*d+c*t) := by
  ext r k
  rw [planeRotation_mul_apply h]
  by_cases hi : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation, h.symm]
    · by_cases hj : k = j
      · subst k
        simp [planeRotation, h.symm]; ring
      · simp [planeRotation, h.symm, hk, hj]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = i
      · subst k
        simp [planeRotation, h.symm]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm]; ring
        · simp [planeRotation, h.symm, hk, hkj]
    · simp [planeRotation, hi, hj]

theorem planeRotation_transpose {i j : Fin 4} (h : i ≠ j) (c s : ℝ) :
    (planeRotation i j c s)ᵀ = planeRotation i j c (-s) := by
  ext r k
  rw [Matrix.transpose_apply]
  by_cases hr : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation]
    · by_cases hj : k = j
      · subst k
        simp [planeRotation, h.symm]
      · simp [planeRotation, hk, hj]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = i
      · subst k
        simp [planeRotation, h.symm]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm]
        · simp [planeRotation, h.symm, hk, hkj]
    · by_cases hk : k = i
      · subst k
        simp [planeRotation, hr, hj]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm, hr, hj]
        · simp [planeRotation, hr, hj, hk, hkj, eq_comm]

/-- The determinant of an actual coordinate plane rotation is the
determinant of its 2-by-2 block. -/
theorem planeRotation_det {i j : Fin 4} (h : i ≠ j) (c s : ℝ) :
    (planeRotation i j c s).det = c^2+s^2 := by
  fin_cases i <;> fin_cases j <;> try norm_num at h
  all_goals
    rw [Matrix.det_succ_row_zero]
    simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, planeRotation]
    ring

theorem planeRotation_mem_SO {i j : Fin 4} (h : i ≠ j) {c s : ℝ}
    (hcs : c^2+s^2 = 1) :
    planeRotation i j c s ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [planeRotation_transpose h, planeRotation_mul h]
    have h1 : c*c-s*(-s)=1 := by nlinarith
    have h2 : s*c+c*(-s)=0 := by ring
    rw [h1, h2, planeRotation_one_zero h]
  · rw [planeRotation_det h, hcs]

theorem planeRotation_mul_inverse {i j : Fin 4} (h : i ≠ j) {c s : ℝ}
    (hcs : c^2+s^2 = 1) :
    planeRotation i j c (-s) * planeRotation i j c s = 1 := by
  rw [planeRotation_mul h]
  have h1 : c*c-(-s)*s=1 := by nlinarith
  have h2 : (-s)*c+c*s=0 := by ring
  rw [h1, h2, planeRotation_one_zero h]

/-- The rational 3-4-5 rotation in the first coordinate plane. -/
def pythagoreanRotation : Matrix (Fin 4) (Fin 4) ℝ :=
  planeRotation 0 1 (3/5) (4/5)

theorem pythagoreanRotation_mem_SO :
    pythagoreanRotation ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  apply planeRotation_mem_SO
  · decide
  · norm_num

/-- Multiplication by the rational rotation maps the lattice of mesh
`5a` into the lattice of mesh `a`, with exact integer coordinates. -/
theorem pythagoreanRotation_lattice (a : ℝ) (z : Fin 4 → ℤ) :
    ∃ w : Fin 4 → ℤ, pythagoreanRotation *ᵥ (fun i ↦ 5*a*(z i : ℝ)) =
      fun i ↦ a*(w i : ℝ) := by
  refine ⟨![3*z 0-4*z 1, 4*z 0+3*z 1, 5*z 2, 5*z 3], ?_⟩
  funext i
  fin_cases i <;>
    norm_num [pythagoreanRotation, planeRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    <;> ring

end TruthMines.Core.Geometry.PythagoreanSO4

end
