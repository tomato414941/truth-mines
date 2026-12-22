module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Determinants of cyclic chains

The determinant of the Laplacian of a cycle of length `a` plus a constant `z + z⁻¹ - 2` is
`(z ^ a - 1) ^ 2 / z ^ a`.  For a symmetric matrix `M` the determinant of the Laplacian of the cycle
plus `M` is the product of these factors over the eigenvalues of `M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Matrix
open scoped Kronecker

variable {a : ℕ} [NeZero a]

/-- The cyclic shift matrix. -/
def cycleShift (R : Type*) [Zero R] [One R] (a : ℕ) : Matrix (ZMod a) (ZMod a) R :=
  Matrix.of fun s s' => if s' = s + 1 then 1 else 0

theorem prod_sub_stdAddChar (z : ℂ) :
    ∏ k : ZMod a, (z - ZMod.stdAddChar k) = z ^ a - 1 := by
  classical
  have ha : 0 < a := NeZero.pos a
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / a)) a :=
    Complex.isPrimitiveRoot_exp a ha.ne'
  have himage : Finset.univ.image (fun k : ZMod a => (ZMod.stdAddChar k : ℂ)) =
      Polynomial.nthRootsFinset a (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
      rw [Polynomial.mem_nthRootsFinset ha, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    · rw [hroot.card_nthRootsFinset, Finset.card_image_of_injective _ ZMod.injective_stdAddChar,
        Finset.card_univ, ZMod.card]
  have h := congrArg (Polynomial.eval z) (Polynomial.X_pow_sub_one_eq_prod ha hroot)
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C] at h
  rw [h, ← himage, Finset.prod_image fun k _ l _ hkl => ZMod.injective_stdAddChar hkl]

theorem det_sub_cycleShift_complex (z : ℂ) :
    (z • (1 : Matrix (ZMod a) (ZMod a) ℂ) - cycleShift ℂ a).det = z ^ a - 1 := by
  let V : Matrix (ZMod a) (ZMod a) ℂ := Matrix.of fun j k => ZMod.stdAddChar (j * k)
  let W : Matrix (ZMod a) (ZMod a) ℂ := Matrix.of fun j k => ZMod.stdAddChar (-(j * k))
  have hVW : V * W = (a : ℂ) • (1 : Matrix (ZMod a) (ZMod a) ℂ) := by
    ext j k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have h1 : ∀ i, V j i * W i k = ZMod.stdAddChar (i * (j - k)) := fun i => by
      change ZMod.stdAddChar (j * i) * ZMod.stdAddChar (-(i * k)) = _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i,
      AddChar.sum_mulShift (j - k) (ZMod.isPrimitive_stdAddChar a), ZMod.card]
    by_cases h : j = k
    · subst h; simp
    · simp [h, sub_eq_zero]
  have hV : V.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hVW
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne a)) h1.symm
  have h2 : (z • (1 : Matrix (ZMod a) (ZMod a) ℂ) - cycleShift ℂ a) * V =
      V * Matrix.diagonal fun k => z - ZMod.stdAddChar k := by
    ext j k
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply]
    have h3 : ∑ i, cycleShift ℂ a j i * V i k = V (j + 1) k := by
      simp [cycleShift]
    rw [h3]
    change z * V j k - ZMod.stdAddChar ((j + 1) * k) = _
    rw [add_mul, one_mul, AddChar.map_add_eq_mul]
    change z * V j k - V j k * _ = _
    ring
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_sub_stdAddChar, mul_comm] at h3
  exact mul_left_cancel₀ hV h3

theorem det_sub_cycleShift (z : ℝ) :
    (z • (1 : Matrix (ZMod a) (ZMod a) ℝ) - cycleShift ℝ a).det = z ^ a - 1 := by
  have h := det_sub_cycleShift_complex (a := a) (z : ℂ)
  have h1 : (z : ℂ) • (1 : Matrix (ZMod a) (ZMod a) ℂ) - cycleShift ℂ a =
      Complex.ofRealHom.mapMatrix (z • (1 : Matrix (ZMod a) (ZMod a) ℝ) - cycleShift ℝ a) := by
    ext j k
    simp only [cycleShift, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, map_sub, map_mul]
    split_ifs <;> simp
  rw [h1, ← RingHom.map_det, Complex.ofRealHom_eq_coe] at h
  exact_mod_cast h

/-- The Laplacian of the cycle of length `a`. -/
def cycleLaplacian (a : ℕ) : Matrix (ZMod a) (ZMod a) ℝ :=
  (2 : ℝ) • 1 - cycleShift ℝ a - (cycleShift ℝ a)ᵀ

/-- The determinant of the massive Laplacian of a cycle. -/
noncomputable def cycleFactor (a : ℕ) (z : ℝ) : ℝ := (z ^ a - 1) ^ 2 / z ^ a

theorem det_cycleLaplacian_add {z d : ℝ} (hz : z ≠ 0) (hd : z + z⁻¹ = 2 + d) :
    (cycleLaplacian a + d • (1 : Matrix (ZMod a) (ZMod a) ℝ)).det = cycleFactor a z := by
  let P := cycleShift ℝ a
  have hP : P * Pᵀ = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∀ i, P j i * Pᵀ i k = if i = j + 1 then (if j = k then 1 else 0) else 0 := by
      intro i
      change (if i = j + 1 then (1 : ℝ) else 0) * (if i = k + 1 then 1 else 0) = _
      by_cases h : i = j + 1
      · subst h; simp [add_left_inj]
      · simp [h]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have h1 : cycleLaplacian a + d • (1 : Matrix (ZMod a) (ZMod a) ℝ) =
      (z • (1 : Matrix (ZMod a) (ZMod a) ℝ) - P) * (z⁻¹ • (z • (1 : Matrix (ZMod a) (ZMod a) ℝ) - P)ᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, smul_sub, smul_smul,
      inv_mul_cancel₀ hz, one_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul,
      Matrix.mul_smul, hP]
    have h2 : (2 : ℝ) • (1 : Matrix (ZMod a) (ZMod a) ℝ) + d • 1 = z • 1 + z⁻¹ • 1 := by
      rw [← add_smul, ← add_smul, hd]
    calc cycleLaplacian a + d • (1 : Matrix (ZMod a) (ZMod a) ℝ)
        = ((2 : ℝ) • (1 : Matrix (ZMod a) (ZMod a) ℝ) + d • 1) - P - Pᵀ := by
          unfold cycleLaplacian; abel
      _ = _ := by rw [h2]; abel
  rw [h1, Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose, det_sub_cycleShift, ZMod.card,
    cycleFactor, inv_pow]
  field_simp

/-- The Laplacian of the cycle plus a symmetric matrix, diagonalized in the second factor. -/
theorem det_cycleLaplacian_kronecker {J : Type*} [Fintype J] [DecidableEq J] {M : Matrix J J ℝ}
    (hM : M.IsHermitian) :
    (cycleLaplacian a ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ M).det =
      ∏ j, (cycleLaplacian a + hM.eigenvalues j • (1 : Matrix (ZMod a) (ZMod a) ℝ)).det := by
  let U : Matrix J J ℝ := hM.eigenvectorUnitary
  let D : Matrix J J ℝ := Matrix.diagonal hM.eigenvalues
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hs : M = U * D * star U := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have h1 : cycleLaplacian a ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ M =
      ((1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ U) *
        (cycleLaplacian a ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ D) *
          ((1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ star U) := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [hU, ← hs]
  have h2 : cycleLaplacian a ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ D =
      Matrix.blockDiagonal fun j =>
        cycleLaplacian a + hM.eigenvalues j • (1 : Matrix (ZMod a) (ZMod a) ℝ) := by
    ext ⟨s, j⟩ ⟨s', j'⟩
    rw [Matrix.blockDiagonal_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply]
    by_cases h : j = j'
    · subst h
      simp [D, mul_comm]
    · simp [D, h]
  have h3 : ((1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ U).det *
      ((1 : Matrix (ZMod a) (ZMod a) ℝ) ⊗ₖ star U).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.det_one]
  rw [h1, Matrix.det_mul, Matrix.det_mul, h2, Matrix.det_blockDiagonal, mul_right_comm, h3, one_mul]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
