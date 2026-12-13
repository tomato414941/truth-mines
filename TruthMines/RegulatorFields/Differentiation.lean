module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.FieldDerivation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Differentiating a system of matrices

A left factor shared by a matrix and a column disappears upon
normalization. A determinant records its logarithmic derivative through
the trace. We use algebraic derivations over a field of constants.
-/

noncomputable section

namespace TruthMines.RegulatorFields

open Matrix Polynomial

variable {k K I : Type*} [Field k] [Field K] [Algebra k K] [Fintype I] [DecidableEq I]

private def jet : K[X] →+* TrivSqZeroExt K K where
  toFun p := (p.coeff 0, p.coeff 1)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [coeff_one]
  map_add' p q := TrivSqZeroExt.ext (coeff_add _ _ _) (coeff_add _ _ _)
  map_mul' p q := TrivSqZeroExt.ext (mul_coeff_zero p q) (mul_coeff_one p q)

private def tangent (D : Derivation k K K) : K →+* TrivSqZeroExt K K where
  toFun x := (x, D x)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change D (x*y) = x * D y + D x * y
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]

public section

lemma det_deriv (D : Derivation k K K) {M N : Matrix I I K} (h : M.map D = M*N) :
    D M.det = M.det * N.trace := by
  let H := 1 + (X : K[X]) • N.map C
  have he : (tangent D).mapMatrix M = jet.mapMatrix (C.mapMatrix M * H) := by
    unfold H
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, RingHom.mapMatrix_apply C,
      ← Matrix.map_mul, ← h]
    refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
    · change M i j = (C (M i j) + X * C (D (M i j))).coeff 0
      simp
    · change D (M i j) = (C (M i j) + X * C (D (M i j))).coeff 1
      simp
  change (tangent D M.det).snd = _
  rw [RingHom.map_det, he, ← RingHom.map_det, det_mul, ← RingHom.map_det]
  change (C M.det * H.det).coeff 1 = _
  rw [coeff_C_mul, Matrix.coeff_det_one_add_X_smul_one]

omit [DecidableEq I] in
lemma mulVec_deriv (D : Derivation k K K) (M : Matrix I I K) (v : I → K) :
    D ∘ (M *ᵥ v) = M *ᵥ (D ∘ v) + M.map D *ᵥ v := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, D.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, Pi.add_apply, map_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma deriv_solution (D : Derivation k K K) {M : Matrix I I K} (hm : M.det ≠ 0)
    {v b w : I → K} (hv : M *ᵥ v = b) (hM : M.map D = 0)
    (hb : D ∘ b = M *ᵥ w) : D ∘ v = w := by
  rw [← hv, mulVec_deriv, hM, zero_mulVec, add_zero] at hb
  have he := congrArg (M⁻¹ *ᵥ ·) hb
  rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
    one_mulVec, one_mulVec] at he

end
end TruthMines.RegulatorFields
